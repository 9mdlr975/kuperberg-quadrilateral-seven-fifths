module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Kernel-checked sparse quadratic replay for the normalized cap inequalities.
    For a nonnegative sum of products, squares and geometric quadratic rows,
    collect coefficients, then dominate each nonconstant monomial by [0,1]. -/

namespace KuperbergQuadrilateral.Cert
set_option maxHeartbeats 4000000

inductive Tree where
  | nil
  | node (c : ℤ) (l r : Tree)

namespace Tree

def plus : Tree → Tree → Tree
  | nil, t => t
  | node c l r, nil => node c l r
  | node c l r, node d x y => node (c+d) (plus l x) (plus r y)

def single : ℕ → ℕ → ℤ → Tree
  | 0, _, c => node c nil nil
  | n+1, k, c => if k % 2 = 0 then node 0 (single n (k/2) c) nil
      else node 0 nil (single n (k/2) c)

def ev (f : ℕ → ℝ) : Tree → ℝ
  | nil => 0
  | node c l r => (c:ℝ)*f 0 + ev (fun i => f (2*i)) l + ev (fun i => f (2*i+1)) r

def bound (zero : Bool) : Tree → ℤ
  | nil => 0
  | node c l r => (if zero then c else max 0 c) + bound zero l + bound false r

theorem ev_plus (f : ℕ → ℝ) (s t : Tree) :
    ev f (plus s t) = ev f s + ev f t := by
  induction s generalizing f t with
  | nil => simp [plus,ev]
  | node c l r il ir =>
    cases t <;> simp [plus,ev,il,ir]
    ring

theorem ev_single (f : ℕ → ℝ) (n k : ℕ) (c : ℤ) (hk : k < 2^n) :
    ev f (single n k c) = (c:ℝ)*f k := by
  induction n generalizing k f with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, single, ev]
  | succ n ih =>
    rw [pow_succ] at hk
    have h : k/2 < 2^n := by omega
    rw [single]
    split
    · simp only [ev, Int.cast_zero, zero_mul, zero_add, add_zero, ih _ _ h]
      congr 2
      omega
    · simp only [ev, Int.cast_zero, zero_mul, zero_add, add_zero, ih _ _ h]
      congr 2
      omega

theorem le_bound (t : Tree) (f : ℕ → ℝ) (b : Bool)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hz : b = true → f 0 = 1) :
    ev f t ≤ (bound b t:ℝ) := by
  induction t generalizing f b with
  | nil => simp [ev,bound]
  | node c l r il ir =>
    simp only [ev, bound, Int.cast_add]
    refine add_le_add (add_le_add ?_ (il _ b (fun i => hf (2*i)) hz))
      (ir _ false (fun i => hf (2*i+1)) (by simp))
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_max, Int.cast_zero]
      exact (mul_le_mul_of_nonneg_right (le_max_right 0 (c:ℝ)) (hf 0).1).trans
        (mul_le_of_le_one_right (le_max_left _ _) (hf 0).2)
    · simp [hz rfl]
end Tree

abbrev Lin := List (ℕ × ℤ)
abbrev Quad := List (Lin × Lin)
abbrev Env := ℕ → ℝ

def lin (x : Env) : Lin → ℝ
  | [] => 0
  | (i,c)::l => (c:ℝ)*x (i%41) + lin x l

def quad (x : Env) : Quad → ℝ
  | [] => 0
  | (a,b)::l => lin x a * lin x b + quad x l

def val (x : Env) (i : ℕ) : ℝ := x (Nat.unpair i).1 * x (Nat.unpair i).2

def mon (i j : ℕ) (c : ℤ) : Tree :=
  Tree.single 11 (if i%41 ≤ j%41 then Nat.pair (i%41) (j%41) else Nat.pair (j%41) (i%41)) c

theorem ev_mon (x : Env) (i j : ℕ) (c : ℤ) :
    Tree.ev (val x) (mon i j c) = (c:ℝ) * x (i%41) * x (j%41) := by
  have h (a b : ℕ) (ha : a < 41) (hb : b < 41) : Nat.pair a b < 2^11 := by
    have h1 := Nat.mul_le_mul (show a ≤ 40 by omega) (show a ≤ 40 by omega)
    have h2 := Nat.mul_le_mul (show b ≤ 40 by omega) (show b ≤ 40 by omega)
    unfold Nat.pair
    split <;> omega
  unfold mon
  split <;> rw [Tree.ev_single _ _ _ _ (h _ _ (by omega) (by omega))] <;>
    simp only [val,Nat.unpair_pair] <;> ring

def times (i : ℕ) (c : ℤ) : Lin → Tree
  | [] => .nil
  | (j,d)::b => (mon i j (c*d)).plus (times i c b)

def prod (w : ℤ) (b : Lin) : Lin → Tree
  | [] => .nil
  | (i,c)::a => (times i (w*c) b).plus (prod w b a)

def collect (w : ℤ) : Quad → Tree
  | [] => .nil
  | (a,b)::l => (prod w b a).plus (collect w l)

theorem ev_times (x : Env) (i : ℕ) (c : ℤ) (b : Lin) :
    Tree.ev (val x) (times i c b) = (c:ℝ)*x (i%41)*lin x b := by
  induction b with
  | nil => simp [Tree.ev,times,lin]
  | cons p l ih =>
    rcases p with ⟨j,d⟩
    rw [times,Tree.ev_plus,ev_mon,ih,lin,Int.cast_mul]
    ring

theorem ev_prod (x : Env) (w : ℤ) (a b : Lin) :
    Tree.ev (val x) (prod w b a) = (w:ℝ)*lin x a*lin x b := by
  induction a with
  | nil => simp [Tree.ev,prod,lin]
  | cons p l ih =>
    rcases p with ⟨i,c⟩
    rw [prod,Tree.ev_plus,ev_times,ih,lin,Int.cast_mul]
    ring

theorem ev_collect (x : Env) (w : ℤ) (q : Quad) :
    Tree.ev (val x) (collect w q) = (w:ℝ)*quad x q := by
  induction q with
  | nil => simp [Tree.ev,collect,quad]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    rw [collect,Tree.ev_plus,ev_prod,ih,quad]
    ring

inductive Row where
  | linear (a b : Lin)
  | square (a : Lin)
  | geometric (q : Quad)

def Row.form : Row → Quad
  | .linear a b => [(a,b)]
  | .square a => [(a,a)]
  | .geometric q => q

def Row.valid (x : Env) : Row → Prop
  | .linear a b => 0 ≤ lin x a ∧ 0 ≤ lin x b
  | .square _ => True
  | .geometric q => 0 ≤ quad x q

theorem Row.nonneg (x : Env) (r : Row) (h : r.valid x) : 0 ≤ quad x r.form := by
  cases r with
  | linear a b => simpa [Row.form,quad] using mul_nonneg h.1 h.2
  | square a => simpa [Row.form,quad] using mul_self_nonneg (lin x a)
  | geometric q => exact h

inductive WeightedSum where
  | leaf (w : ℕ) (r : Row)
  | join (a b : WeightedSum)

def WeightedSum.tree : WeightedSum → Tree
  | .leaf w r => collect w r.form
  | .join a b => a.tree.plus b.tree

def WeightedSum.valid (x : Env) : WeightedSum → Prop
  | .leaf _ r => r.valid x
  | .join a b => a.valid x ∧ b.valid x

theorem WeightedSum.nonneg (x : Env) (c : WeightedSum) (h : c.valid x) : 0 ≤ Tree.ev (val x) c.tree := by
  induction c with
  | leaf w r =>
    rw [tree,ev_collect]
    exact mul_nonneg (by positivity) (r.nonneg x h)
  | join a b ia ib =>
    rw [tree,Tree.ev_plus]
    exact add_nonneg (ia h.1) (ib h.2)

theorem impossible (c : WeightedSum) (hc : c.tree.bound true < 0) (x : Env)
    (h0 : x 0 = 1) (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hv : c.valid x) : False := by
  have h : ∀ i, 0 ≤ val x i ∧ val x i ≤ 1 := by
    intro i
    exact ⟨mul_nonneg (hb _).1 (hb _).1, (mul_le_of_le_one_right (hb _).1 (hb _).2).trans (hb _).2⟩
  have hh : val x 0 = 1 := by
    change val x (Nat.pair 0 0) = 1
    simp [val,h0]
  have := (c.nonneg x hv).trans (c.tree.le_bound _ true h (fun _ => hh))
  exact (Int.cast_lt_zero.mpr hc : (c.tree.bound true:ℝ) < 0).not_ge this
end KuperbergQuadrilateral.Cert

/-! A real scalar interface to the normalized geometry.
The ten scalar definitions use the four corners 0,1,2,3 = BL,BR,TR,TL.
In a cap, a point stores (z,6t), where t=X-Y, z=1-X-Y. -/
namespace KuperbergQuadrilateral.Cert
set_option maxHeartbeats 2500000

def u (x : Env) (i : ℕ) := x (1+i)
def m (x : Env) (i : ℕ) := x (5+i)
def p (x : Env) (i : ℕ) := x (9+i)
def d (x : Env) (i : ℕ) := x (13+i)
def e (x : Env) (i : ℕ) := x (17+i)
def v (x : Env) (i : ℕ) := x (21+i)
def w (x : Env) (i : ℕ) := x (25+i)
def g (x : Env) (i : ℕ) := x (29+i)
def h (x : Env) (i : ℕ) := x (33+i)
def J (x : Env) (i : ℕ) := x (37+i)
def X (i : ℕ) := Nat.xor i 1
def Y (i : ℕ) := Nat.xor i 3
inductive Tag | P | V | W | G | H | M
def pt (x : Env) (i : ℕ) : Tag → ℝ × ℝ
  | .P => (p x i,3*(m x (X i)-m x (Y i)))
  | .V => (v x i,2*(d x (X i)-d x (Y i)-1-v x i))
  | .W => (w x i,2*(1+w x i+e x (X i)-e x (Y i)))
  | .G => (g x i,6*(1+2*d x i-3*g x i))
  | .H => (h x i,6*(3*h x i-1-2*e x i))
  | .M => (m x i,12*J x i-6)
def cross (a b : ℝ × ℝ) := a.2*b.1 - a.1*b.2

inductive Dir | M | D | E
def base : Dir → ℝ | .M => 2 | _ => 4
def scale : Dir → ℝ | .M => 8 | _ => 12
def supZ (x : Env) : Dir → ℕ → ℝ | .M => m x | .D => d x | .E => e x
def endZ (x : Env) : Dir → ℕ → ℝ | .M => p x | .D => v x | .E => w x
def height (x : Env) (r : Dir) (i : ℕ) := base r + supZ x r i + supZ x r (i+2)
def width (x : Env) (r : Dir) (i : ℕ) := 2 + endZ x r (X i) + endZ x r (Y i)
noncomputable def trap (x : Env) (r : Dir) (i : ℕ) := height x r i * width x r i / scale r
def total (x : Env) := u x 0 + u x 1 + u x 2 + u x 3

/- Only rows with nonzero weight enter the geometric interface. -/
inductive PairRow : ℕ → Tag → Tag → Prop where
  | r0HW : PairRow 0 .H .W
  | r0MW : PairRow 0 .M .W
  | r1HW : PairRow 1 .H .W
  | r1HG : PairRow 1 .H .G
  | r1HM : PairRow 1 .H .M
  | r2HW : PairRow 2 .H .W
  | r3HW : PairRow 3 .H .W
  | r3HG : PairRow 3 .H .G

inductive TripleRow : ℕ → Tag → Tag → Tag → Prop where
  | r0PGW : TripleRow 0 .P .G .W
  | r0PMW : TripleRow 0 .P .M .W
  | r0VPW : TripleRow 0 .V .P .W
  | r0VPG : TripleRow 0 .V .P .G
  | r0VMW : TripleRow 0 .V .M .W
  | r0HPW : TripleRow 0 .H .P .W
  | r0HMW : TripleRow 0 .H .M .W
  | r0MGW : TripleRow 0 .M .G .W
  | r1PGW : TripleRow 1 .P .G .W
  | r1HPG : TripleRow 1 .H .P .G
  | r1HGW : TripleRow 1 .H .G .W
  | r1HMW : TripleRow 1 .H .M .W
  | r1HMG : TripleRow 1 .H .M .G
  | r1MPW : TripleRow 1 .M .P .W
  | r1MPG : TripleRow 1 .M .P .G
  | r2VPW : TripleRow 2 .V .P .W
  | r2VPG : TripleRow 2 .V .P .G
  | r2VMW : TripleRow 2 .V .M .W
  | r2HVG : TripleRow 2 .H .V .G
  | r2HVM : TripleRow 2 .H .V .M
  | r2HWG : TripleRow 2 .H .W .G
  | r2HMW : TripleRow 2 .H .M .W
  | r2MWG : TripleRow 2 .M .W .G
  | r3HPW : TripleRow 3 .H .P .W
  | r3HPG : TripleRow 3 .H .P .G
  | r3HMG : TripleRow 3 .H .M .G

structure Feasible (x : Env) : Prop where
  one : x 0 = 1
  box : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  ord01 : m x 1 ≤ m x 0
  ord02 : m x 2 ≤ m x 0
  ord13 : m x 3 ≤ m x 1
  area : ∀ i, i < 4 → m x i ≤ u x i
  gp : ∀ i, i < 4 → d x i ≤ g x i
  hp : ∀ i, i < 4 → e x i ≤ h x i
  below : ∀ i, i < 4 → ∀ j, (pt x i j).1 ≤ m x i
  left : ∀ i, i < 4 → ∀ j, 0 ≤ 6*(1-(pt x i j).1)+(pt x i j).2
  right : ∀ i, i < 4 → ∀ j, 0 ≤ 6*(1-(pt x i j).1)-(pt x i j).2
  ds : ∀ i, i < 4 → ∀ j, 0 ≤ 6*(1+2*d x i-3*(pt x i j).1)-(pt x i j).2
  es : ∀ i, i < 4 → ∀ j, 0 ≤ 6*(1+2*e x i-3*(pt x i j).1)+(pt x i j).2
  pair : ∀ i, i < 4 → ∀ j k, PairRow i j k →
    0 ≤ 6*(2*u x i-(pt x i j).1-(pt x i k).1)+cross (pt x i j) (pt x i k)
  triple : ∀ i, i < 4 → ∀ j k l, TripleRow i j k l →
    0 ≤ 6*(2*u x i-(pt x i j).1-(pt x i l).1)+cross (pt x i j) (pt x i k)
      +cross (pt x i k) (pt x i l)

def Bad (x : Env) := ∀ r i, i < 2 → (97999 : ℝ)/100000 ≤ trap x r i

theorem product_row {x : Env} (bad : Bad x) (r : Dir) (i : ℕ) (hi : i < 2) :
    0 ≤ 100000*height x r i*width x r i-97999*scale r := by
  have hs : 0 < scale r := by cases r <;> norm_num [scale]
  have := (le_div_iff₀ hs).mp (bad r i hi)
  linarith

theorem tangent_row {x : Env} (geom : Feasible x) (bad : Bad x) (r : Dir) (i : ℕ)
    (hi : i < 2) (t : ℝ) :
    0 ≤ (100000*t*t)*width x r i + (100*97999*scale r)*(100*height x r i-2*t) := by
  have hn (j) : 0 ≤ supZ x r j := by
    cases r <;> exact (geom.box _).1
  have hb : 0 < base r := by cases r <;> norm_num [base]
  have hh : 0 < height x r i := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg hb (hn _)) (hn _)
  have hs : 0 < scale r := by cases r <;> norm_num [scale]
  apply nonneg_of_mul_nonneg_left _ hh
  linarith only [mul_nonneg (sq_nonneg t) (product_row bad r i hi),
    mul_nonneg hs.le (sq_nonneg (100*height x r i-t))]

/-- A shared corner of the frame and two single-contact corners force a+b>1/2. -/
theorem forced_sum {a b U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : 2*((1-2*a)+(1-2*b))-(1-2*a)*(1-2*b) ≤ U) (hc : U < 7/4) :
    1/2 < a+b := by
  by_contra! h
  nlinarith [sq_nonneg (a-b), mul_nonneg (show 0 ≤ 1/2-(a+b) by linarith)
    (show 0 ≤ 5+2*(a+b) by linarith)]

theorem budget {a b k U : ℝ} (ha : 1/14 < a) (hb : 1/14 < b)
    (hk : 7/10 ≤ k) (hup : k ≤ 5/7)
    (hF : 2*((1-2*a)+(1-2*b))-(1-2*a)*(1-2*b) ≤ U)
    (hu : U ≤ 8*(k+(1-7/5*k)*(1-(a+b)/2)-1/2)) : U ≤ 43/25 := by
  have scale0 : 0 ≤ 1-7/5*k := by linarith
  have coarse : U ≤ 306/175 := by
    nlinarith [mul_nonneg scale0 (show 0 ≤ (a+b)/2-1/14 by linarith)]
  have hh := forced_sum (by linarith : 0 ≤ a) (by linarith : 0 ≤ b) hF (by linarith)
  nlinarith [mul_nonneg scale0 (show 0 ≤ (a+b)/2-1/4 by linarith)]

theorem frame_height_bound {k a T : ℝ} (hk : 0 < k) (_ha : a ≤ 1/2)
    (hhex : 1/4+(1-a)*T/2 ≤ k) (ht : 7/5*k < T) (hup : k < 5/7) : 1/14 < a := by
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ 1/14-a by linarith) (show 0 ≤ T by linarith)]

theorem bad_regime_interval {k Q : ℝ} (hk : 0 < k) (hbox : 7/5*k < 1)
    (hq : 7/5*k < Q) (hQ : Q ≤ 2*k^2) : 7/10 < k ∧ k < 5/7 := by
  constructor
  · exact lt_of_mul_lt_mul_right (by linarith : 7/10*k < k*k) hk.le
  · linarith

theorem refined_total {a b Tx Ty k : ℝ} (ha : a < 1) (hb : b < 1)
    (hx : 7/5*k < Tx) (hy : 7/5*k < Ty) :
    (1-a)*(1-Tx)/2 + (1-b)*(1-Ty)/2 < (1-7/5*k)*(1-(a+b)/2) := by
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hx),
    mul_pos (sub_pos.mpr hb) (sub_pos.mpr hy)]
end KuperbergQuadrilateral.Cert

/-! The 621 weighted rows and their balanced sum. Coordinates 1 through 40 are u,m,p,d,e,v,w,g,h,J,
in blocks of four. Coordinate 0 is the constant 1. -/
namespace KuperbergQuadrilateral.Cert.Data
set_option maxHeartbeats 80000000
set_option maxRecDepth 12000

def a01 : Lin := [(5,1),(6,-1)]
def a02 : Lin := [(5,1),(7,-1)]
def a0a : Lin := [(1,1),(5,-1)]
def a0d : Lin := [(13,1)]
def a0e : Lin := [(17,1)]
def a0g : Lin := [(13,-1),(29,1)]
def a0ge : Lin := [(0,12),(13,12),(17,12),(29,-36)]
def a0gl : Lin := [(0,12),(13,12),(29,-24)]
def a0gm : Lin := [(5,1),(29,-1)]
def a0h : Lin := [(17,-1),(33,1)]
def a0hd : Lin := [(0,12),(13,12),(17,12),(33,-36)]
def a0hm : Lin := [(5,1),(33,-1)]
def a0hr : Lin := [(0,12),(17,12),(33,-24)]
def a0md : Lin := [(0,12),(5,-18),(13,12),(37,-12)]
def a0me : Lin := [(5,-18),(17,12),(37,12)]
def a0ml : Lin := [(5,-6),(37,12)]
def a0mr : Lin := [(0,12),(5,-6),(37,-12)]
def a0p : Lin := [(9,1)]
def a0pd : Lin := [(0,6),(6,-3),(8,3),(9,-18),(13,12)]
def a0pe : Lin := [(0,6),(6,3),(8,-3),(9,-18),(17,12)]
def a0pm : Lin := [(5,1),(9,-1)]
def a0pr : Lin := [(0,6),(6,-3),(8,3),(9,-6)]
def a0r : Lin := [(21,1)]
def a0ve : Lin := [(0,4),(14,2),(16,-2),(17,12),(21,-20)]
def a0vl : Lin := [(0,4),(14,2),(16,-2),(21,-8)]
def a0w : Lin := [(25,1)]
def a0wd : Lin := [(0,4),(13,12),(18,-2),(20,2),(25,-20)]
def a0we : Lin := [(0,8),(17,12),(18,2),(20,-2),(25,-16)]
def a0wm : Lin := [(5,1),(25,-1)]
def a0wr : Lin := [(0,4),(18,-2),(20,2),(25,-8)]
def a1 : Lin := [(0,1)]
def a13 : Lin := [(6,1),(8,-1)]
def a1a : Lin := [(2,1),(6,-1)]
def a1d : Lin := [(14,1)]
def a1e : Lin := [(18,1)]
def a1g : Lin := [(14,-1),(30,1)]
def a1ge : Lin := [(0,12),(14,12),(18,12),(30,-36)]
def a1gm : Lin := [(6,1),(30,-1)]
def a1h : Lin := [(18,-1),(34,1)]
def a1hd : Lin := [(0,12),(14,12),(18,12),(34,-36)]
def a1hm : Lin := [(6,1),(34,-1)]
def a1hr : Lin := [(0,12),(18,12),(34,-24)]
def a1md : Lin := [(0,12),(6,-18),(14,12),(38,-12)]
def a1me : Lin := [(6,-18),(18,12),(38,12)]
def a1ml : Lin := [(6,-6),(38,12)]
def a1mr : Lin := [(0,12),(6,-6),(38,-12)]
def a1p : Lin := [(10,1)]
def a1pd : Lin := [(0,6),(5,-3),(7,3),(10,-18),(14,12)]
def a1pe : Lin := [(0,6),(5,3),(7,-3),(10,-18),(18,12)]
def a1pm : Lin := [(6,1),(10,-1)]
def a1ve : Lin := [(0,4),(13,2),(15,-2),(18,12),(22,-20)]
def a1vm : Lin := [(6,1),(22,-1)]
def a1w : Lin := [(26,1)]
def a1wd : Lin := [(0,4),(14,12),(17,-2),(19,2),(26,-20)]
def a1wm : Lin := [(6,1),(26,-1)]
def a1wr : Lin := [(0,4),(17,-2),(19,2),(26,-8)]
def a2a : Lin := [(3,1),(7,-1)]
def a2d : Lin := [(15,1)]
def a2e : Lin := [(19,1)]
def a2g : Lin := [(15,-1),(31,1)]
def a2ge : Lin := [(0,12),(15,12),(19,12),(31,-36)]
def a2gm : Lin := [(7,1),(31,-1)]
def a2h : Lin := [(19,-1),(35,1)]
def a2hd : Lin := [(0,12),(15,12),(19,12),(35,-36)]
def a2hm : Lin := [(7,1),(35,-1)]
def a2md : Lin := [(0,12),(7,-18),(15,12),(39,-12)]
def a2me : Lin := [(7,-18),(19,12),(39,12)]
def a2mr : Lin := [(0,12),(7,-6),(39,-12)]
def a2p : Lin := [(11,1)]
def a2pd : Lin := [(0,6),(6,3),(8,-3),(11,-18),(15,12)]
def a2pe : Lin := [(0,6),(6,-3),(8,3),(11,-18),(19,12)]
def a2pm : Lin := [(7,1),(11,-1)]
def a2r : Lin := [(23,1)]
def a2u : Lin := [(0,1),(3,-1)]
def a2ve : Lin := [(0,4),(14,-2),(16,2),(19,12),(23,-20)]
def a2vl : Lin := [(0,4),(14,-2),(16,2),(23,-8)]
def a2vm : Lin := [(7,1),(23,-1)]
def a2w : Lin := [(27,1)]
def a2wd : Lin := [(0,4),(15,12),(18,2),(20,-2),(27,-20)]
def a2wm : Lin := [(7,1),(27,-1)]
def a2wr : Lin := [(0,4),(18,2),(20,-2),(27,-8)]
def a3a : Lin := [(4,1),(8,-1)]
def a3d : Lin := [(16,1)]
def a3e : Lin := [(20,1)]
def a3g : Lin := [(16,-1),(32,1)]
def a3gl : Lin := [(0,12),(16,12),(32,-24)]
def a3gm : Lin := [(8,1),(32,-1)]
def a3h : Lin := [(20,-1),(36,1)]
def a3hm : Lin := [(8,1),(36,-1)]
def a3ml : Lin := [(8,-6),(40,12)]
def a3mr : Lin := [(0,12),(8,-6),(40,-12)]
def a3p : Lin := [(12,1)]
def a3pd : Lin := [(0,6),(5,3),(7,-3),(12,-18),(16,12)]
def a3pe : Lin := [(0,6),(5,-3),(7,3),(12,-18),(20,12)]
def a3pl : Lin := [(0,6),(5,-3),(7,3),(12,-6)]
def a3pm : Lin := [(8,1),(12,-1)]
def a3vm : Lin := [(8,1),(24,-1)]
def a3w : Lin := [(28,1)]
def a3wd : Lin := [(0,4),(16,12),(17,2),(19,-2),(28,-20)]
def a3wm : Lin := [(8,1),(28,-1)]
def a3wr : Lin := [(0,4),(17,2),(19,-2),(28,-8)]
def aB : Lin := [(0,43),(1,-25),(2,-25),(3,-25),(4,-25)]
def aD02 : Lin := [(0,-19554340000),(13,11759880000),(15,11759880000),(22,22562500000),(24,22562500000)]
def aD10 : Lin := [(0,-16794460000),(14,11759880000),(16,11759880000),(21,18062500000),(23,18062500000)]
def aD11 : Lin := [(0,-18299400000),(14,11759880000),(16,11759880000),(21,20250000000),(23,20250000000)]
def aD12 : Lin := [(0,-19554340000),(14,11759880000),(16,11759880000),(21,22562500000),(23,22562500000)]
def aE01 : Lin := [(0,-18299400000),(17,11759880000),(19,11759880000),(26,20250000000),(28,20250000000)]
def aE02 : Lin := [(0,-19554340000),(17,11759880000),(19,11759880000),(26,22562500000),(28,22562500000)]
def aE10 : Lin := [(0,-16794460000),(18,11759880000),(20,11759880000),(25,18062500000),(27,18062500000)]
def aE11 : Lin := [(0,-18299400000),(18,11759880000),(20,11759880000),(25,20250000000),(27,20250000000)]
def aE12 : Lin := [(0,-19554340000),(18,11759880000),(20,11759880000),(25,22562500000),(27,22562500000)]
def aM00 : Lin := [(0,-11407548800),(5,7839920000),(7,7839920000),(10,6604900000),(12,6604900000)]
def aM01 : Lin := [(0,-12632508800),(5,7839920000),(7,7839920000),(10,7952400000),(12,7952400000)]
def aM02 : Lin := [(0,-13607468800),(5,7839920000),(7,7839920000),(10,9424900000),(12,9424900000)]
def aM10 : Lin := [(0,-11407548800),(6,7839920000),(8,7839920000),(9,6604900000),(11,6604900000)]
def aM11 : Lin := [(0,-12632508800),(6,7839920000),(8,7839920000),(9,7952400000),(11,7952400000)]
def aM12 : Lin := [(0,-13607468800),(6,7839920000),(8,7839920000),(9,9424900000),(11,9424900000)]
def q0hw : Quad := [([(0,1)],[(1,12),(25,-6),(33,-6)]),([(25,1)],[(0,-6),(17,-12),(33,18)]),([(33,1)],[(0,-2),(18,-2),(20,2),(25,-2)])]
def q0mw : Quad := [([(0,1)],[(1,12),(5,-6),(25,-6)]),([(25,1)],[(0,-6),(37,12)]),([(5,1)],[(0,-2),(18,-2),(20,2),(25,-2)])]
def q0pgw : Quad := [([(0,1)],[(1,12),(9,-6),(25,-6)]),([(29,1)],[(6,3),(8,-3)]),([(9,1)],[(0,-6),(13,-12),(29,18)]),([(25,1)],[(0,6),(13,12),(29,-18)]),([(29,1)],[(0,-2),(18,-2),(20,2),(25,-2)])]
def q0pmw : Quad := [([(0,1)],[(1,12),(9,-6),(25,-6)]),([(5,1)],[(6,3),(8,-3)]),([(9,1)],[(0,6),(37,-12)]),([(25,1)],[(0,-6),(37,12)]),([(5,1)],[(0,-2),(18,-2),(20,2),(25,-2)])]
def q0vpw : Quad := [([(0,1)],[(1,12),(21,-6),(25,-6)]),([(9,1)],[(0,-2),(14,2),(16,-2),(21,-2)]),([(21,1)],[(6,-3),(8,3)]),([(25,1)],[(6,3),(8,-3)]),([(9,1)],[(0,-2),(18,-2),(20,2),(25,-2)])]
def q0vpg : Quad := [([(0,1)],[(1,12),(21,-6),(29,-6)]),([(9,1)],[(0,-2),(14,2),(16,-2),(21,-2)]),([(21,1)],[(6,-3),(8,3)]),([(29,1)],[(6,3),(8,-3)]),([(9,1)],[(0,-6),(13,-12),(29,18)])]
def q0vmw : Quad := [([(0,1)],[(1,12),(21,-6),(25,-6)]),([(5,1)],[(0,-2),(14,2),(16,-2),(21,-2)]),([(21,1)],[(0,6),(37,-12)]),([(25,1)],[(0,-6),(37,12)]),([(5,1)],[(0,-2),(18,-2),(20,2),(25,-2)])]
def q0hpw : Quad := [([(0,1)],[(1,12),(25,-6),(33,-6)]),([(9,1)],[(0,-6),(17,-12),(33,18)]),([(33,1)],[(6,-3),(8,3)]),([(25,1)],[(6,3),(8,-3)]),([(9,1)],[(0,-2),(18,-2),(20,2),(25,-2)])]
def q0hmw : Quad := [([(0,1)],[(1,12),(25,-6),(33,-6)]),([(5,1)],[(0,-6),(17,-12),(33,18)]),([(33,1)],[(0,6),(37,-12)]),([(25,1)],[(0,-6),(37,12)]),([(5,1)],[(0,-2),(18,-2),(20,2),(25,-2)])]
def q0mgw : Quad := [([(0,1)],[(1,12),(5,-6),(25,-6)]),([(29,1)],[(0,-6),(37,12)]),([(5,1)],[(0,-6),(13,-12),(29,18)]),([(25,1)],[(0,6),(13,12),(29,-18)]),([(29,1)],[(0,-2),(18,-2),(20,2),(25,-2)])]
def qM0 : Quad := [([(0,200000),(5,100000),(7,100000)],[(0,2),(10,1),(12,1)]),([(0,-783992)],[(0,1)])]
def qE0 : Quad := [([(0,400000),(17,100000),(19,100000)],[(0,2),(26,1),(28,1)]),([(0,-1175988)],[(0,1)])]
def q1hw : Quad := [([(0,1)],[(2,12),(26,-6),(34,-6)]),([(26,1)],[(0,-6),(18,-12),(34,18)]),([(34,1)],[(0,-2),(17,-2),(19,2),(26,-2)])]
def q1hg : Quad := [([(0,1)],[(2,12),(30,-6),(34,-6)]),([(30,1)],[(0,-6),(18,-12),(34,18)]),([(34,1)],[(0,-6),(14,-12),(30,18)])]
def q1hm : Quad := [([(0,1)],[(2,12),(6,-6),(34,-6)]),([(6,1)],[(0,-6),(18,-12),(34,18)]),([(34,1)],[(0,6),(38,-12)])]
def q1pgw : Quad := [([(0,1)],[(2,12),(10,-6),(26,-6)]),([(30,1)],[(5,3),(7,-3)]),([(10,1)],[(0,-6),(14,-12),(30,18)]),([(26,1)],[(0,6),(14,12),(30,-18)]),([(30,1)],[(0,-2),(17,-2),(19,2),(26,-2)])]
def q1hpg : Quad := [([(0,1)],[(2,12),(30,-6),(34,-6)]),([(10,1)],[(0,-6),(18,-12),(34,18)]),([(34,1)],[(5,-3),(7,3)]),([(30,1)],[(5,3),(7,-3)]),([(10,1)],[(0,-6),(14,-12),(30,18)])]
def q1hgw : Quad := [([(0,1)],[(2,12),(26,-6),(34,-6)]),([(30,1)],[(0,-6),(18,-12),(34,18)]),([(34,1)],[(0,-6),(14,-12),(30,18)]),([(26,1)],[(0,6),(14,12),(30,-18)]),([(30,1)],[(0,-2),(17,-2),(19,2),(26,-2)])]
def q1hmw : Quad := [([(0,1)],[(2,12),(26,-6),(34,-6)]),([(6,1)],[(0,-6),(18,-12),(34,18)]),([(34,1)],[(0,6),(38,-12)]),([(26,1)],[(0,-6),(38,12)]),([(6,1)],[(0,-2),(17,-2),(19,2),(26,-2)])]
def q1hmg : Quad := [([(0,1)],[(2,12),(30,-6),(34,-6)]),([(6,1)],[(0,-6),(18,-12),(34,18)]),([(34,1)],[(0,6),(38,-12)]),([(30,1)],[(0,-6),(38,12)]),([(6,1)],[(0,-6),(14,-12),(30,18)])]
def q1mpw : Quad := [([(0,1)],[(2,12),(6,-6),(26,-6)]),([(10,1)],[(0,-6),(38,12)]),([(6,1)],[(5,-3),(7,3)]),([(26,1)],[(5,3),(7,-3)]),([(10,1)],[(0,-2),(17,-2),(19,2),(26,-2)])]
def q1mpg : Quad := [([(0,1)],[(2,12),(6,-6),(30,-6)]),([(10,1)],[(0,-6),(38,12)]),([(6,1)],[(5,-3),(7,3)]),([(30,1)],[(5,3),(7,-3)]),([(10,1)],[(0,-6),(14,-12),(30,18)])]
def qM1 : Quad := [([(0,200000),(6,100000),(8,100000)],[(0,2),(9,1),(11,1)]),([(0,-783992)],[(0,1)])]
def qD1 : Quad := [([(0,400000),(14,100000),(16,100000)],[(0,2),(21,1),(23,1)]),([(0,-1175988)],[(0,1)])]
def qE1 : Quad := [([(0,400000),(18,100000),(20,100000)],[(0,2),(25,1),(27,1)]),([(0,-1175988)],[(0,1)])]
def q2hw : Quad := [([(0,1)],[(3,12),(27,-6),(35,-6)]),([(27,1)],[(0,-6),(19,-12),(35,18)]),([(35,1)],[(0,-2),(18,2),(20,-2),(27,-2)])]
def q2vpw : Quad := [([(0,1)],[(3,12),(23,-6),(27,-6)]),([(11,1)],[(0,-2),(14,-2),(16,2),(23,-2)]),([(23,1)],[(6,3),(8,-3)]),([(27,1)],[(6,-3),(8,3)]),([(11,1)],[(0,-2),(18,2),(20,-2),(27,-2)])]
def q2vpg : Quad := [([(0,1)],[(3,12),(23,-6),(31,-6)]),([(11,1)],[(0,-2),(14,-2),(16,2),(23,-2)]),([(23,1)],[(6,3),(8,-3)]),([(31,1)],[(6,-3),(8,3)]),([(11,1)],[(0,-6),(15,-12),(31,18)])]
def q2vmw : Quad := [([(0,1)],[(3,12),(23,-6),(27,-6)]),([(7,1)],[(0,-2),(14,-2),(16,2),(23,-2)]),([(23,1)],[(0,6),(39,-12)]),([(27,1)],[(0,-6),(39,12)]),([(7,1)],[(0,-2),(18,2),(20,-2),(27,-2)])]
def q2hvg : Quad := [([(0,1)],[(3,12),(31,-6),(35,-6)]),([(23,1)],[(0,-6),(19,-12),(35,18)]),([(35,1)],[(0,2),(14,2),(16,-2),(23,2)]),([(31,1)],[(0,-2),(14,-2),(16,2),(23,-2)]),([(23,1)],[(0,-6),(15,-12),(31,18)])]
def q2hvm : Quad := [([(0,1)],[(3,12),(7,-6),(35,-6)]),([(23,1)],[(0,-6),(19,-12),(35,18)]),([(35,1)],[(0,2),(14,2),(16,-2),(23,2)]),([(7,1)],[(0,-2),(14,-2),(16,2),(23,-2)]),([(23,1)],[(0,6),(39,-12)])]
def q2hwg : Quad := [([(0,1)],[(3,12),(31,-6),(35,-6)]),([(27,1)],[(0,-6),(19,-12),(35,18)]),([(35,1)],[(0,-2),(18,2),(20,-2),(27,-2)]),([(31,1)],[(0,2),(18,-2),(20,2),(27,2)]),([(27,1)],[(0,-6),(15,-12),(31,18)])]
def q2hmw : Quad := [([(0,1)],[(3,12),(27,-6),(35,-6)]),([(7,1)],[(0,-6),(19,-12),(35,18)]),([(35,1)],[(0,6),(39,-12)]),([(27,1)],[(0,-6),(39,12)]),([(7,1)],[(0,-2),(18,2),(20,-2),(27,-2)])]
def q2mwg : Quad := [([(0,1)],[(3,12),(7,-6),(31,-6)]),([(27,1)],[(0,-6),(39,12)]),([(7,1)],[(0,-2),(18,2),(20,-2),(27,-2)]),([(31,1)],[(0,2),(18,-2),(20,2),(27,2)]),([(27,1)],[(0,-6),(15,-12),(31,18)])]
def q3hw : Quad := [([(0,1)],[(4,12),(28,-6),(36,-6)]),([(28,1)],[(0,-6),(20,-12),(36,18)]),([(36,1)],[(0,-2),(17,2),(19,-2),(28,-2)])]
def q3hg : Quad := [([(0,1)],[(4,12),(32,-6),(36,-6)]),([(32,1)],[(0,-6),(20,-12),(36,18)]),([(36,1)],[(0,-6),(16,-12),(32,18)])]
def q3hpw : Quad := [([(0,1)],[(4,12),(28,-6),(36,-6)]),([(12,1)],[(0,-6),(20,-12),(36,18)]),([(36,1)],[(5,3),(7,-3)]),([(28,1)],[(5,-3),(7,3)]),([(12,1)],[(0,-2),(17,2),(19,-2),(28,-2)])]
def q3hpg : Quad := [([(0,1)],[(4,12),(32,-6),(36,-6)]),([(12,1)],[(0,-6),(20,-12),(36,18)]),([(36,1)],[(5,3),(7,-3)]),([(32,1)],[(5,-3),(7,3)]),([(12,1)],[(0,-6),(16,-12),(32,18)])]
def q3hmg : Quad := [([(0,1)],[(4,12),(32,-6),(36,-6)]),([(8,1)],[(0,-6),(20,-12),(36,18)]),([(36,1)],[(0,6),(40,-12)]),([(32,1)],[(0,-6),(40,12)]),([(8,1)],[(0,-6),(16,-12),(32,18)])]
def block0 : WeightedSum := (.join (.join (.join (.join (.leaf 41271111576096478330880 (.linear a1 aB))
    (.leaf 38334440106174906892288 (.linear aB a0a)))
    (.join (.leaf 21875898273726315102208 (.linear aB a0d))
    (.leaf 172680349971245688684544 (.linear aB a0e))))
    (.join (.join (.leaf 23985794673314178793472 (.linear aB a0r))
    (.leaf 262315695869419682004992 (.linear aB a0w)))
    (.join (.leaf 3567835505008677224448 (.linear aB a0gl))
    (.leaf 3648507800518783401984 (.linear aB a0md)))))
    (.join (.join (.join (.leaf 2127701525651105513472 (.linear aB a0me))
    (.leaf 37766900236114200625152 (.linear aB a1a)))
    (.join (.leaf 74725226783463939506176 (.linear aB a1d))
    (.leaf 168654656281789094428672 (.linear aB a1e))))
    (.join (.join (.leaf 168205921461613048627200 (.linear aB a1w))
    (.leaf 47799526448794825654272 (.linear aB a1p)))
    (.join (.leaf 52545735671931413200896 (.linear aB a1h))
    (.leaf 62347903854329376800768 (.linear aB a1wm))))))
def block1 : WeightedSum := (.join (.join (.join (.join (.leaf 52294540607889596219392 (.linear aB a1gm))
    (.leaf 12834209391539757514752 (.linear aB a1mr)))
    (.join (.leaf 3420035435450 (.linear aB aM10))
    (.leaf 1411988674823449477120 (.linear aB a2u))))
    (.join (.join (.leaf 1247627635670064824320 (.linear aB a2d))
    (.leaf 59306801556119118413824 (.linear aB a2e)))
    (.join (.leaf 83286949199988819755008 (.linear aB a2r))
    (.leaf 337842843989207720919040 (.linear aB a2w)))))
    (.join (.join (.join (.leaf 59593569569339451899904 (.linear aB a2p))
    (.leaf 4017954565452442107904 (.linear aB a2h)))
    (.join (.leaf 5981413502896187392 (.linear aB a2ge))
    (.leaf 147752809752636227584 (.linear aB a2md))))
    (.join (.join (.leaf 147752809752636227584 (.linear aB a2me))
    (.leaf 90655295916458479976448 (.linear aB a3d)))
    (.join (.leaf 206858724712065928265728 (.linear aB a3e))
    (.leaf 138432471198233490620416 (.linear aB a3w))))))
def block2 : WeightedSum := (.join (.join (.join (.join (.leaf 47799526448794825654272 (.linear aB a3p))
    (.leaf 66460313853287920041984 (.linear aB a3g)))
    (.join (.leaf 61784323011606011183104 (.linear aB a3h))
    (.leaf 26429796128464375382016 (.linear aB a3wm))))
    (.join (.join (.leaf 341477949979871215091712 (.linear a01 a13))
    (.leaf 165398145489500492529664 (.linear a01 a0vl)))
    (.join (.leaf 34332482057821388537856 (.linear a01 a0ge))
    (.leaf 2749316802983553124007936 (.linear a01 a0hm)))))
    (.join (.join (.join (.leaf 12998236338050891251712 (.linear a01 a0hd))
    (.leaf 21037324794100474445824 (.linear a01 a0md)))
    (.join (.leaf 71902703951538 (.linear a01 aM02))
    (.leaf 3195488933160926167695360 (.linear a01 a1e))))
    (.join (.join (.leaf 3766776080798271028592640 (.linear a01 a1g))
    (.leaf 3495566849118586064076800 (.linear a01 a1h)))
    (.join (.leaf 5012446919895921197056 (.linear a01 a1wr))
    (.leaf 20439249392847 (.linear a01 aE10))))))
def block3 : WeightedSum := (.join (.join (.join (.join (.leaf 54841269591753843802112 (.linear a01 a2wm))
    (.leaf 907191237801204670005248 (.linear a01 a3g)))
    (.join (.leaf 3194869602791254149562368 (.linear a01 a3h))
    (.leaf 307093880779657904652288 (.linear a01 a3pm))))
    (.join (.join (.leaf 209327206146722070790144 (.linear a02 a0a))
    (.leaf 3075701235073707147264 (.linear a02 a0pe)))
    (.join (.leaf 26298126859606413017088 (.linear a02 a0wr))
    (.leaf 110369479925910671982592 (.linear a02 a0gm)))))
    (.join (.join (.join (.leaf 22065624138825712271360 (.linear a02 a0ge))
    (.leaf 2694756515606372770906112 (.linear a02 a0hm)))
    (.join (.leaf 39387502059577583599616 (.linear a02 a0md))
    (.leaf 223515702898239530336256 (.linear a02 a1a))))
    (.join (.join (.leaf 87219689422713329287168 (.linear a02 a1wr))
    (.leaf 2848895365022493924392960 (.linear a02 a1gm)))
    (.join (.leaf 9696512640910605942784 (.linear a02 a1md))
    (.leaf 17712405861084 (.linear a02 aM11))))))
def block4 : WeightedSum := (.join (.join (.join (.join (.leaf 41830780439685 (.linear a02 aD11))
    (.leaf 66544413563198214504448 (.linear a02 a2d)))
    (.join (.leaf 260979537005721327501312 (.linear a02 a2h))
    (.leaf 509499508979388204974080 (.linear a02 a3d))))
    (.join (.join (.leaf 3222309113935521302708224 (.linear a02 a3hm))
    (.leaf 375397070417546641932288 (.linear a13 a0wr)))
    (.join (.leaf 1111870456623828836548608 (.linear a13 a0gm))
    (.leaf 26643915243992 (.linear a13 aE02)))))
    (.join (.join (.join (.leaf 1752555240746219045126144 (.linear a13 a1gm))
    (.leaf 2885171533994582318514176 (.linear a13 a1hm)))
    (.join (.leaf 52245152795246605631488 (.linear a13 a1md))
    (.leaf 9720195910946 (.linear a13 aD11))))
    (.join (.join (.leaf 41302516836450 (.linear a13 aE11))
    (.leaf 399468233804242711740416 (.linear a13 a2a)))
    (.join (.leaf 30738297661986030223360 (.linear a13 a2vl))
    (.leaf 608020646322665915678720 (.linear a13 a2hm))))))
def block5 : WeightedSum := (.join (.join (.join (.join (.leaf 2008312265059849658695680 (.linear a13 a3d))
    (.leaf 1179502705680467915440128 (.linear a13 a3p)))
    (.join (.leaf 5056916210211021597442048 (.linear a13 a3g))
    (.leaf 6472512872826714479132672 (.linear a13 a3h))))
    (.join (.join (.leaf 958361002654372621975552 (.linear a0a a0a))
    (.leaf 89211426446450184159232 (.linear a0a a0pe)))
    (.join (.leaf 74126443158343306444800 (.linear a0a a0ve))
    (.leaf 64768926239670918971392 (.linear a0a a0wr)))))
    (.join (.join (.join (.leaf 68501364653866635755520 (.linear a0a a0wd))
    (.leaf 59463925083477957935104 (.linear a0a a0ge)))
    (.join (.leaf 98018080971105119502336 (.linear a0a a0md))
    (.leaf 59997924099413162065920 (.linear a0a a0me))))
    (.join (.join (.leaf 126790540082109 (.linear a0a aM02))
    (.leaf 131400698281101 (.linear a0a aE02)))
    (.join (.leaf 1902533508557227616632832 (.linear a0a a1a))
    (.leaf 1735663938981055327895552 (.linear a0a a1h))))))
def block6 : WeightedSum := (.join (.join (.join (.join (.leaf 318277814785238114500608 (.linear a0a a1wm))
    (.leaf 1307363515197239913873408 (.linear a0a a1gm)))
    (.join (.leaf 422020547182769989484544 (.linear a0a a1hm))
    (.leaf 286166092585636458397696 (.linear a0a a1mr))))
    (.join (.join (.leaf 34689142202857471082496 (.linear a0a a1md))
    (.leaf 328624275496408 (.linear a0a aM10)))
    (.join (.leaf 74323415427358 (.linear a0a aD10))
    (.leaf 36528742658917 (.linear a0a aD11)))))
    (.join (.join (.join (.leaf 417089930850874 (.linear a0a aE11))
    (.leaf 923061285783786456350720 (.linear a0a a2a)))
    (.join (.leaf 100448864136311047454720 (.linear a0a a2h))
    (.leaf 6442579822367612076032 (.linear a0a a2pd))))
    (.join (.join (.leaf 5383272152606568349696 (.linear a0a a2gm))
    (.leaf 958361002654372621975552 (.linear a0a a3a)))
    (.join (.leaf 1012230380458664607612928 (.linear a0a a3d))
    (.leaf 1661507846332198017826816 (.linear a0a a3g))))))
def block7 : WeightedSum := (.join (.join (.join (.join (.leaf 1544608075290150397018112 (.linear a0a a3h))
    (.leaf 8233068911155151372288 (.linear a0a a3wd)))
    (.join (.leaf 903681007344026061373440 (.linear a0d a3a))
    (.leaf 666758528384772970905600 (.linear a0e a0hm))))
    (.join (.join (.leaf 304731403709242830487552 (.linear a0e a2a))
    (.leaf 1689047110793545031614464 (.linear a0e a3a)))
    (.join (.leaf 599644866832854499196928 (.linear a0r a3a))
    (.leaf 70278903083192022990848 (.linear a0w a0md)))))
    (.join (.join (.join (.leaf 747303826296341658599424 (.linear a0w a3a))
    (.leaf 269869987797591971069952 (.linear a0w a3h)))
    (.join (.leaf 796399254404204685426688 (.linear a0p a3h))
    (.leaf 6843214535881827287040 (.linear a0g a0pr))))
    (.join (.join (.leaf 94485868703023982706688 (.linear a0g a0pd))
    (.leaf 46295275257180582838272 (.linear a0g a0md)))
    (.join (.leaf 183427212733119 (.linear a0g aM10))
    (.leaf 15232646412744544747520 (.linear a0h a0pd))))))
def block8 : WeightedSum := (.join (.join (.join (.join (.leaf 835726627760563350929408 (.linear a0h a0wr))
    (.leaf 22535874619250759958528 (.linear a0h a0md)))
    (.join (.leaf 70544220080781526040576 (.linear a0h a0me))
    (.leaf 15842519930098 (.linear a0h aM02))))
    (.join (.join (.leaf 2971482749382 (.linear a0h aE02))
    (.leaf 435482790039830 (.linear a0h aE10)))
    (.join (.leaf 3136630122216312291721216 (.linear a0h a3h))
    (.leaf 2094010635236075242520576 (.linear a0h a3hm)))))
    (.join (.join (.join (.leaf 25880316828727 (.linear a0pm aM01))
    (.leaf 221086941896896589856768 (.linear a0pm a1hm)))
    (.join (.leaf 951867097687 (.linear a0pm aD11))
    (.leaf 241502411489935284502528 (.linear a0pm a2wm))))
    (.join (.join (.leaf 2629231335029324382208 (.linear a0pd a0pe))
    (.leaf 15582065331618562703360 (.linear a0pd a0wr)))
    (.join (.leaf 5785843260764874342400 (.linear a0pd a0md))
    (.leaf 1125798596056 (.linear a0pd aM01))))))
def block9 : WeightedSum := (.join (.join (.join (.join (.leaf 58266149845 (.linear a0pd aE01))
    (.leaf 72415903619510297427968 (.linear a0pd a1g)))
    (.join (.leaf 473910309845150793728 (.linear a0pd a1pe))
    (.leaf 1168010186047360073728 (.linear a0pd a1md))))
    (.join (.join (.leaf 932361741170662572032 (.linear a0pd a1me))
    (.leaf 5951180024965 (.linear a0pd aM11)))
    (.join (.leaf 812384165048 (.linear a0pd aD11))
    (.leaf 149535337572404658176 (.linear a0pd a2d)))))
    (.join (.join (.join (.leaf 24693522830227517440 (.linear a0pd a2h))
    (.leaf 58994476718131511296 (.linear a0pd a3wd)))
    (.join (.leaf 4361383450772021706752 (.linear a0pe a0vl))
    (.leaf 3944669414848726564864 (.linear a0pe a0ve))))
    (.join (.join (.leaf 14648463502285111033856 (.linear a0pe a0hm))
    (.leaf 89211426446450184159232 (.linear a0pe a1a)))
    (.join (.leaf 102127581943924107771904 (.linear a0pe a1h))
    (.leaf 658685508499748421632 (.linear a0pe a1pd))))))
def block10 : WeightedSum := (.join (.join (.join (.join (.leaf 279164279188062502912 (.linear a0pe a1wd))
    (.leaf 98244752831351776870400 (.linear a0pe a1hm)))
    (.join (.leaf 235648444876697665536 (.linear a0pe a1ml))
    (.leaf 3338475142456 (.linear a0pe aD10))))
    (.join (.join (.leaf 12730811086462 (.linear a0pe aE12))
    (.leaf 77210240647255493181440 (.linear a0pe a2a)))
    (.join (.leaf 51526053415822141947904 (.linear a0pe a2pm))
    (.leaf 224303006358607036416 (.linear a0pe a2gm)))))
    (.join (.join (.join (.leaf 24693522830227517440 (.linear a0pe a2hm))
    (.leaf 35977041548573635772416 (.linear a0pe a3a)))
    (.join (.leaf 20386724730208182599680 (.linear a0pe a3pm))
    (.leaf 60977685569858378399744 (.linear a0pe a3gm))))
    (.join (.join (.leaf 7111884949999978545152 (.linear a0vl a0md))
    (.leaf 1398197285414 (.linear a0vl aD02)))
    (.join (.leaf 1577341312607548866560 (.linear a0vl a1ve))
    (.leaf 6058172659644344827904 (.linear a0vl a1md))))))
def block11 : WeightedSum := (.join (.join (.join (.join (.leaf 46486410055572061683712 (.linear a0vl a2hm))
    (.leaf 13473207523066840612864 (.linear a0vl a3p)))
    (.join (.leaf 31546826252150980476928 (.linear a0vl a3vm))
    (.leaf 118526828300366201749504 (.linear a0vl a3gm))))
    (.join (.join (.leaf 74126443158343306444800 (.linear a0ve a1a))
    (.leaf 2423269063857737826304 (.linear a0ve a1me)))
    (.join (.leaf 10604332144159 (.linear a0ve aM10))
    (.leaf 74126443158343306444800 (.linear a0ve a2a)))))
    (.join (.join (.join (.leaf 1171322211372482953216 (.linear a0ve a2h))
    (.leaf 40575178326010404798464 (.linear a0ve a2vm)))
    (.join (.leaf 43822929765022228480 (.linear a0ve a2vl))
    (.leaf 968772274823857176576 (.linear a0ve a2ve))))
    (.join (.join (.leaf 74374430616506765148160 (.linear a0ve a3d))
    (.leaf 65945294535139029680128 (.linear a0ve a3g)))
    (.join (.leaf 5389283009226736664576 (.linear a0ve a3pm))
    (.leaf 7779107906664137752576 (.linear a0ve a3hm))))))
def block12 : WeightedSum := (.join (.join (.join (.join (.leaf 377014791026868402257920 (.linear a0wm a0me))
    (.leaf 25052984867119 (.linear a0wm aE11)))
    (.join (.leaf 478192358223163022114816 (.linear a0wr a0hm))
    (.leaf 265319014647836737536 (.linear a0wr a0ml))))
    (.join (.join (.leaf 66739550788492772507648 (.linear a0wr a1a))
    (.leaf 79374907991103822102528 (.linear a0wr a1h)))
    (.join (.leaf 79374907991103822102528 (.linear a0wr a1hm))
    (.leaf 89580449964 (.linear a0wr aM10)))))
    (.join (.join (.join (.leaf 2659985575892289585152 (.linear a0wr a2wr))
    (.leaf 2300742054400792985600 (.linear a0wr a2wd)))
    (.join (.leaf 44523478662477667893248 (.linear a0wr a2gm))
    (.leaf 128162369018660988649472 (.linear a0wr a2hm))))
    (.join (.join (.leaf 21879174115840030146560 (.linear a0wr a3gm))
    (.leaf 12335253380214414114816 (.linear a0wr a3hm)))
    (.join (.leaf 140781143960204557156352 (.linear a0wd a0gm))
    (.leaf 278371160603 (.linear a0wd aE02))))))
def block13 : WeightedSum := (.join (.join (.join (.join (.leaf 67713114834337884274688 (.linear a0wd a1a))
    (.leaf 8774892499464 (.linear a0wd aM11)))
    (.join (.leaf 2642428487397 (.linear a0wd aD11))
    (.leaf 76629288894 (.linear a0wd aE11))))
    (.join (.join (.leaf 74326202921152529039360 (.linear a0wd a2a))
    (.leaf 4967608965280649183232 (.linear a0wd a3g)))
    (.join (.leaf 124513955293257498624 (.linear a0we a0me))
    (.leaf 77371288841332 (.linear a0gm aM11)))))
    (.join (.join (.join (.leaf 59463925083477957935104 (.linear a0ge a1a))
    (.leaf 12720353505888 (.linear a0ge aM11)))
    (.join (.leaf 59463925083477957935104 (.linear a0ge a2a))
    (.leaf 84595368109134527332352 (.linear a0ge a2pm))))
    (.join (.join (.leaf 59463925083477957935104 (.linear a0ge a3a))
    (.leaf 224443029584249928810496 (.linear a0hm a0mr)))
    (.join (.leaf 37768521031995302608896 (.linear a0hm a0md))
    (.leaf 18775987889088 (.linear a0hm aM01))))))
def block14 : WeightedSum := (.join (.join (.join (.join (.leaf 3310818742367 (.linear a0hm aE01))
    (.leaf 51194981988326587760640 (.linear a0hm a1hm)))
    (.join (.leaf 348627496735487 (.linear a0hm aE12))
    (.leaf 121642575595986887901184 (.linear a0hm a3h))))
    (.join (.join (.leaf 2133124249513607823360 (.linear a0hr a1h))
    (.leaf 9318527917946 (.linear a0hd aM11)))
    (.join (.leaf 110848626588444344320 (.linear a0hd a2h))
    (.leaf 74104661414670722138112 (.linear a0hd a2pm)))))
    (.join (.join (.join (.leaf 110848626588444344320 (.linear a0hd a2hm))
    (.leaf 25582691982895833153536 (.linear a0hd a3h)))
    (.join (.leaf 1927903655999826034688 (.linear a0ml a0md))
    (.leaf 281610118709159690240 (.linear a0ml a3h))))
    (.join (.join (.leaf 47077079650395249180672 (.linear a0mr a1h))
    (.leaf 224303006358607003648 (.linear a0mr a2g)))
    (.join (.leaf 182054721971 (.linear a0md aE02))
    (.leaf 98806330790633870983168 (.linear a0md a1a))))))
def block15 : WeightedSum := (.join (.join (.join (.join (.leaf 23467509892429877248 (.linear a0md a1pd))
    (.leaf 72415903619510297427968 (.linear a0md a1gm)))
    (.join (.leaf 235648444876697567232 (.linear a0md a1me))
    (.leaf 9746912142992 (.linear a0md aM11))))
    (.join (.join (.leaf 92193242703819184275456 (.linear a0md a2a))
    (.leaf 149535337572404658176 (.linear a0md a2g)))
    (.join (.leaf 5846224955352211783680 (.linear a0md a2h))
    (.leaf 113578579311267128803328 (.linear a0md a2pm)))))
    (.join (.join (.join (.leaf 149535337572404658176 (.linear a0md a2gm))
    (.leaf 5870918478182438928384 (.linear a0md a2hm)))
    (.join (.leaf 91212695012969566699520 (.linear a0md a3a))
    (.leaf 18878517917567059755008 (.linear a0md a3g))))
    (.join (.join (.leaf 8952800755276452986880 (.linear a0md a3pm))
    (.leaf 10388358975581237280768 (.linear a0md a3wm)))
    (.join (.leaf 23846126882847711035392 (.linear a0md a3gm))
    (.leaf 19736816550870838673408 (.linear a0md a3hm))))))
def block16 : WeightedSum := (.join (.join (.join (.join (.leaf 1927903655999826034688 (.linear a0me a0me))
    (.leaf 202844921702 (.linear a0me aE01)))
    (.join (.leaf 60786173918941913546752 (.linear a0me a1a))
    (.leaf 47077079650395257569280 (.linear a0me a1h))))
    (.join (.join (.leaf 23467509892429873152 (.linear a0me a1pe))
    (.leaf 72415903619510297427968 (.linear a0me a1gm)))
    (.join (.leaf 235648444876697567232 (.linear a0me a1me))
    (.leaf 2370448693298 (.linear a0me aD12)))))
    (.join (.join (.join (.leaf 54173085832127243616256 (.linear a0me a2a))
    (.leaf 373838343931011661824 (.linear a0me a2g)))
    (.join (.leaf 6090715209368062656512 (.linear a0me a2h))
    (.leaf 36067235185336317378560 (.linear a0me a2pm))))
    (.join (.join (.leaf 6685406080317874241536 (.linear a0me a2vl))
    (.leaf 149535337572404658176 (.linear a0me a2gm)))
    (.join (.leaf 6115408732198290849792 (.linear a0me a2hm))
    (.leaf 53192538141277642817536 (.linear a0me a3a))))))
def block17 : WeightedSum := (.join (.join (.join (.join (.leaf 74349292157547629772800 (.linear a0me a3g))
    (.leaf 8952800755276452986880 (.linear a0me a3pm)))
    (.join (.leaf 10388358975581237280768 (.linear a0me a3wm))
    (.leaf 79316901122828272664576 (.linear a0me a3gm))))
    (.join (.join (.leaf 20018426669579997544448 (.linear a0me a3hm))
    (.leaf 413933786691162 (.linear aM00 a3g)))
    (.join (.leaf 19289 (.linear aM01 aE02))
    (.leaf 4798531435598 (.linear aM01 a1wd)))))
    (.join (.join (.join (.leaf 18616532743658 (.linear aM01 a1md))
    (.leaf 131785063442621 (.linear aM01 a2hm)))
    (.join (.leaf 41226442494088 (.linear aM01 a3d))
    (.leaf 126790540082109 (.linear aM02 a1a))))
    (.join (.join (.leaf 770798709854103 (.linear aM02 a1gm))
    (.leaf 82861910756429 (.linear aM02 a1hm)))
    (.join (.leaf 20461965966479 (.linear aM02 a1md))
    (.leaf 5502 (.linear aM02 aD11))))))
def block18 : WeightedSum := (.join (.join (.join (.join (.leaf 28730297806136 (.linear aM02 a2e))
    (.leaf 111195613589651 (.linear aM02 a2h)))
    (.join (.leaf 113949771620455 (.linear aM02 a3d))
    (.leaf 5465199237747 (.linear aM02 a3wd))))
    (.join (.join (.leaf 122882141797440 (.linear aM02 a3gm))
    (.leaf 6966649378640 (.linear aM02 a3gl)))
    (.join (.leaf 361 (.linear aD02 aM11))
    (.leaf 1328534852434 (.linear aD02 a2wm)))))
    (.join (.join (.join (.leaf 5965239882065 (.linear aD02 a3hm))
    (.leaf 16527989132527 (.linear aE01 a1a)))
    (.join (.leaf 353221730236065 (.linear aE01 a1h))
    (.leaf 171381459407 (.linear aE01 a1wd))))
    (.join (.join (.leaf 18091 (.linear aE01 aE10))
    (.leaf 75945612718142 (.linear aE01 a2a)))
    (.join (.leaf 310160459808 (.linear aE01 a2wd))
    (.leaf 6004455503620 (.linear aE01 a2hm))))))
def block19 : WeightedSum := (.join (.join (.join (.join (.leaf 126078670777506 (.linear aE01 a3a))
    (.leaf 133219797195582 (.linear aE01 a3pm)))
    (.join (.leaf 114470536769504 (.linear aE02 a1a))
    (.leaf 130869417318353 (.linear aE02 a1e))))
    (.join (.join (.leaf 97220233737810 (.linear aE02 a1g))
    (.leaf 5985148895199 (.linear aE02 a1pe)))
    (.join (.leaf 81681335448767 (.linear aE02 a1hm))
    (.leaf 8064278423192 (.linear aE02 a1hr)))))
    (.join (.join (.join (.leaf 1160970317093 (.linear aE02 a1hd))
    (.leaf 2347698692062 (.linear aE02 a1mr)))
    (.join (.leaf 49132488981262 (.linear aE02 a2a))
    (.leaf 3340453927237 (.linear aE02 a2g))))
    (.join (.join (.leaf 4371593962384 (.linear aE02 a2h))
    (.leaf 3340453927237 (.linear aE02 a2gm)))
    (.join (.leaf 23860118126525 (.linear aE02 a3hm))
    (.leaf 944172505902855128875008 (.linear a1a a1a))))))
def block20 : WeightedSum := (.join (.join (.join (.join (.leaf 1730934440063883053891584 (.linear a1a a1h))
    (.leaf 270982825613513461858304 (.linear a1a a1wm)))
    (.join (.leaf 1307363515197239913873408 (.linear a1a a1gm))
    (.leaf 417291048265597648371712 (.linear a1a a1hm))))
    (.join (.join (.leaf 290501466593044499267584 (.linear a1a a1mr))
    (.leaf 30353768195449480544256 (.linear a1a a1md)))
    (.join (.leaf 317943711249352 (.linear a1a aM10))
    (.leaf 8870788541242 (.linear a1a aM11)))))
    (.join (.join (.join (.leaf 115276054256040 (.linear a1a aD10))
    (.leaf 415127981812440 (.linear a1a aE11)))
    (.join (.leaf 1760862848899 (.linear a1a aE12))
    (.leaf 908872789032268963250176 (.linear a1a a2a))))
    (.join (.join (.leaf 100448864136311047454720 (.linear a1a a2h))
    (.leaf 6442579822367612076032 (.linear a1a a2pd)))
    (.join (.leaf 5383272152606568349696 (.linear a1a a2gm))
    (.leaf 944172505902855128875008 (.linear a1a a3a))))))
def block21 : WeightedSum := (.join (.join (.join (.join (.leaf 988582885872802432286720 (.linear a1a a3d))
    (.leaf 1661507846332198017826816 (.linear a1a a3g)))
    (.join (.leaf 1544608075290150397018112 (.linear a1a a3h))
    (.leaf 5868319452569018564608 (.linear a1a a3wd))))
    (.join (.join (.leaf 602900180743661048299520 (.linear a1d a1gm))
    (.leaf 28217204908007572373504 (.linear a1d a1md)))
    (.join (.leaf 1868130669586598798032896 (.linear a1d a3a))
    (.leaf 1261230054576562049646592 (.linear a1e a1hm)))))
    (.join (.join (.join (.leaf 58005941824152 (.linear a1e aD11))
    (.leaf 73198364953091466330112 (.linear a1e a2hm)))
    (.join (.leaf 433289628208134325534720 (.linear a1e a3a))
    (.leaf 18744695209002912448512 (.linear a1w a1md))))
    (.join (.join (.leaf 93357356937594034716672 (.linear a1w a3a))
    (.leaf 538343915229711750397952 (.linear a1w a3h)))
    (.join (.leaf 1194988161219870565859328 (.linear a1p a2a))
    (.leaf 1877078605075053937688576 (.linear a1p a3a))))))
def block22 : WeightedSum := (.join (.join (.join (.join (.leaf 61381470625194718527488 (.linear a1g a1pd))
    (.leaf 164505119354044 (.linear a1g aM11)))
    (.join (.leaf 113514160086113 (.linear a1g aD11))
    (.leaf 111826993745514 (.linear a1g aE12))))
    (.join (.join (.leaf 112673729397757321412608 (.linear a1g a2d))
    (.leaf 1058741650919817750773760 (.linear a1g a2h)))
    (.join (.leaf 1707884038717698973106176 (.linear a1g a2pm))
    (.leaf 279901856010889737535488 (.linear a1g a2vm)))))
    (.join (.join (.join (.leaf 1071100784961145056264192 (.linear a1g a2hm))
    (.leaf 222885698115335698251776 (.linear a1g a3d)))
    (.join (.leaf 150177978415727882797056 (.linear a1g a3e))
    (.leaf 474085945689047354572800 (.linear a1g a3p))))
    (.join (.join (.leaf 98683094359688093892608 (.linear a1g a3g))
    (.leaf 2248911290633479444758528 (.linear a1g a3wm)))
    (.join (.leaf 86773913632030213537792 (.linear a1h a1pe))
    (.leaf 354285586302772680065024 (.linear a1h a1wr))))))
def block23 : WeightedSum := (.join (.join (.join (.join (.leaf 56531262218548327481344 (.linear a1h a1ge))
    (.leaf 4492417963903574081536 (.linear a1h a1hd)))
    (.join (.leaf 42268596805436138586112 (.linear a1h a1md))
    (.leaf 57056298707636335935488 (.linear a1h a1me))))
    (.join (.join (.leaf 239657717560158 (.linear a1h aM11))
    (.leaf 216013834693782 (.linear a1h aD11)))
    (.join (.leaf 151749962423117 (.linear a1h aE11))
    (.leaf 1313643391798285204193280 (.linear a1h a2a)))))
    (.join (.join (.join (.leaf 2111803338465517175308288 (.linear a1h a2h))
    (.leaf 1833113272727786542333952 (.linear a1h a2hm)))
    (.join (.leaf 1313643391798285204193280 (.linear a1h a3a))
    (.leaf 307648398276315385430016 (.linear a1h a3d))))
    (.join (.join (.leaf 486217275543224431149056 (.linear a1h a3h))
    (.leaf 482573972771614601773056 (.linear a1h a3hm)))
    (.join (.leaf 682090443855183237611520 (.linear a1pm a3a))
    (.leaf 3229636005650 (.linear a1pe aD10))))))
def block24 : WeightedSum := (.join (.join (.join (.join (.leaf 134590724839094278422528 (.linear a1vm a3hm))
    (.leaf 407783481442 (.linear a1ve aM11)))
    (.join (.leaf 1498753380401894916096 (.linear a1ve a2wm))
    (.leaf 494163098311425303511040 (.linear a1wm a1gm))))
    (.join (.join (.leaf 25832921065379812343808 (.linear a1wm a1me))
    (.leaf 320571582301386 (.linear a1wm aE11)))
    (.join (.leaf 9907641111146892623872 (.linear a1wr a2pm))
    (.leaf 2869516896501029666816 (.linear a1wr a2hm)))))
    (.join (.join (.join (.leaf 8676186382457900105728 (.linear a1wr a3wm))
    (.leaf 3563068274262833364992 (.linear a1wd a1me)))
    (.join (.leaf 498347221525 (.linear a1wd aM11))
    (.leaf 100547692902452677312512 (.linear a1gm a1me))))
    (.join (.join (.leaf 715263819273 (.linear a1gm aM10))
    (.leaf 127261549715920 (.linear a1gm aD10)))
    (.join (.leaf 124597360315218 (.linear a1gm aE11))
    (.leaf 1307363515197239913873408 (.linear a1gm a2a))))))
def block25 : WeightedSum := (.join (.join (.join (.join (.leaf 7972887017167852142592 (.linear a1gm a2pd))
    (.leaf 14493655958749580361728 (.linear a1gm a2pe)))
    (.join (.leaf 13995092800544486457344 (.linear a1gm a2ve))
    (.leaf 343309278925760167936 (.linear a1gm a2hd))))
    (.join (.join (.leaf 1073281153719498702848 (.linear a1gm a2md))
    (.leaf 1073281153719498702848 (.linear a1gm a2me)))
    (.join (.leaf 1307363515197239913873408 (.linear a1gm a3a))
    (.leaf 6790614814814886548209664 (.linear a1gm a3pm)))))
    (.join (.join (.join (.leaf 2768988346206848548864 (.linear a1gm a3wd))
    (.leaf 2741197065546891264000 (.linear a1ge a3g)))
    (.join (.leaf 375280938384026631143424 (.linear a1hm a1mr))
    (.leaf 21123648246313444704256 (.linear a1hm a1md))))
    (.join (.join (.leaf 311443027297309 (.linear a1hm aM10))
    (.leaf 242174679725901 (.linear a1hm aD10)))
    (.join (.leaf 170127985553944 (.linear a1hm aE10))
    (.leaf 623206216798655588859904 (.linear a1hm a2h))))))
def block26 : WeightedSum := (.join (.join (.join (.join (.leaf 45567152930532867702784 (.linear a1hm a3h))
    (.leaf 780965222688272005726208 (.linear a1hm a3pm)))
    (.join (.leaf 698697319427369598976000 (.linear a1hm a3hm))
    (.leaf 18243707479679026855936 (.linear a1hd a3h))))
    (.join (.join (.leaf 290501466593044499267584 (.linear a1mr a2a))
    (.leaf 20482518346282251059200 (.linear a1mr a2hm)))
    (.join (.leaf 320855234788493979811840 (.linear a1mr a3a))
    (.leaf 41768785106624109871104 (.linear a1mr a3g)))))
    (.join (.join (.join (.leaf 18690103830237084123136 (.linear a1mr a3wm))
    (.leaf 5722647145743 (.linear a1md aD10)))
    (.join (.leaf 5698776745768 (.linear a1md aD11))
    (.leaf 10383113359601 (.linear a1md aE11))))
    (.join (.join (.leaf 30353768195449480544256 (.linear a1md a2a))
    (.leaf 2278977313222168674304 (.linear a1md a2g)))
    (.join (.leaf 20482518346282251059200 (.linear a1md a2h))
    (.leaf 265411299873857503232 (.linear a1md a2wd))))))
def block27 : WeightedSum := (.join (.join (.join (.join (.leaf 318716545174827968757760 (.linear a1md a3pm))
    (.leaf 1232308491850016358400 (.linear a1md a3pe)))
    (.join (.leaf 34279847909415331037184 (.linear a1md a3wm))
    (.leaf 10803236699841 (.linear a1me aD11))))
    (.join (.join (.leaf 11640583835678 (.linear a1me aE10))
    (.leaf 2278977313222168674304 (.linear a1me a2g)))
    (.join (.leaf 265411299873857503232 (.linear a1me a2wd))
    (.leaf 41768785106624118259712 (.linear a1me a3g)))))
    (.join (.join (.join (.leaf 57987414672411 (.linear aM10 a2d))
    (.leaf 260419648573312 (.linear aM10 a2e)))
    (.join (.leaf 61716020865577 (.linear aM10 a2g))
    (.leaf 258619595683279 (.linear aM10 a2h))))
    (.join (.join (.leaf 183547298076344 (.linear aM10 a3a))
    (.leaf 166179403209352 (.linear aM10 a3gm)))
    (.join (.leaf 120577034384200 (.linear aM10 a3hm))
    (.leaf 8699 (.linear aM11 aD11))))))
def block28 : WeightedSum := (.join (.join (.join (.join (.leaf 245776008857794 (.linear aM11 a2a))
    (.leaf 9506313683328 (.linear aM11 a2pm)))
    (.join (.leaf 51766208984647 (.linear aM11 a2gm))
    (.leaf 214797616760788 (.linear aM11 a2hm))))
    (.join (.join (.leaf 72613823314249 (.linear aM11 a3d))
    (.leaf 12639248015707 (.linear aM11 a3e)))
    (.join (.leaf 8155669628840 (.linear aM11 a3vm))
    (.leaf 28953 (.linear aM12 aE10)))))
    (.join (.join (.join (.leaf 115276054256040 (.linear aD10 a2a))
    (.leaf 52132505623573 (.linear aD10 a3hm)))
    (.join (.leaf 2926 (.linear aD11 aE10))
    (.leaf 42348607851606 (.linear aD11 a2vm))))
    (.join (.join (.leaf 860407003005 (.linear aD11 a2ve))
    (.leaf 17208140060105 (.linear aD11 a2hm)))
    (.join (.leaf 2263182842136 (.linear aD11 a3pm))
    (.leaf 2755023192822 (.linear aD11 a3pd))))))
def block29 : WeightedSum := (.join (.join (.join (.join (.leaf 18466261719163 (.linear aD11 a3gm))
    (.leaf 39579429370029 (.linear aD12 a2wm)))
    (.join (.leaf 392626398303 (.linear aD12 a2wd))
    (.leaf 33003127495309 (.linear aD12 a3g))))
    (.join (.join (.leaf 34839278656732 (.linear aD12 a3h))
    (.leaf 34258315436048 (.linear aE10 a2d)))
    (.join (.leaf 100319493711171 (.linear aE10 a2g))
    (.leaf 77911910018429 (.linear aE10 a2pm)))))
    (.join (.join (.join (.leaf 321693484868604 (.linear aE10 a3a))
    (.leaf 17969756516548 (.linear aE10 a3wd)))
    (.join (.leaf 225327508256806 (.linear aE10 a3gm))
    (.leaf 20404263797332 (.linear aE10 a3hm))))
    (.join (.join (.leaf 142835242502431 (.linear aE11 a2a))
    (.leaf 154479143308283 (.linear aE11 a2h)))
    (.join (.leaf 5819346789370 (.linear aE11 a2pd))
    (.leaf 107072033800388 (.linear aE11 a2gm))))))
def block30 : WeightedSum := (.join (.join (.join (.join (.leaf 205111190328001 (.linear aE11 a2hm))
    (.leaf 228343614159969 (.linear aE12 a2a)))
    (.join (.leaf 177032549773626 (.linear aE12 a3g))
    (.leaf 35299716870586245316608 (.linear a2a a2u))))
    (.join (.join (.leaf 19424118601556206551040 (.linear a2a a2d))
    (.leaf 401654644571649989410816 (.linear a2a a2w)))
    (.join (.leaf 100054907582887680278528 (.linear a2a a2p))
    (.leaf 100448864136311047454720 (.linear a2a a2h)))))
    (.join (.join (.join (.leaf 149535337572404690944 (.linear a2a a2ge))
    (.leaf 4674367934665523724288 (.linear a2a a2md)))
    (.join (.leaf 4674367934665523724288 (.linear a2a a2me))
    (.leaf 1059002719303630562787328 (.linear a2a a3d))))
    (.join (.join (.leaf 657796899072311132422144 (.linear a2a a3e))
    (.leaf 153616436562135716200448 (.linear a2a a3w)))
    (.join (.leaf 1194988161219870565859328 (.linear a2a a3p))
    (.leaf 1661507846332198017826816 (.linear a2a a3g))))))
def block31 : WeightedSum := (.join (.join (.join (.join (.leaf 1544608075290150397018112 (.linear a2a a3h))
    (.leaf 35299716870586245316608 (.linear a2u a3a)))
    (.join (.leaf 31190690891751625850880 (.linear a2d a3a))
    (.leaf 26333475092530567577600 (.linear a2d a3g))))
    (.join (.join (.leaf 70150505184299958927360 (.linear a2d a3h))
    (.leaf 26333475092530567577600 (.linear a2d a3gm)))
    (.join (.leaf 272196291873704121466880 (.linear a2e a2hm))
    (.leaf 1255094677189236896038912 (.linear a2e a3e)))))
    (.join (.join (.join (.leaf 868851526824388240343040 (.linear a2e a3p))
    (.leaf 1485580359349329704517632 (.linear a2e a3h)))
    (.join (.leaf 2082173729999720594538496 (.linear a2r a3a))
    (.leaf 155582158133282755051520 (.linear a2r a3h))))
    (.join (.join (.leaf 2635482529291041457045504 (.linear a2w a3a))
    (.leaf 368552014839307267211264 (.linear a2w a3h)))
    (.join (.leaf 842252491359160845205504 (.linear a2p a3a))
    (.leaf 1097598340257450827972608 (.linear a2p a3g))))))
def block32 : WeightedSum := (.join (.join (.join (.join (.leaf 9909729346440273068032 (.linear a2g a2vl))
    (.leaf 13668410092632542281728 (.linear a2g a2wm)))
    (.join (.leaf 29413614003768325570560 (.linear a2g a3e))
    (.leaf 17321961174015995281408 (.linear a2g a3g))))
    (.join (.join (.leaf 17321961174015995281408 (.linear a2g a3gm))
    (.leaf 47378569612672257490944 (.linear a2h a2h)))
    (.join (.leaf 117495139778217216311296 (.linear a2h a2wm))
    (.leaf 641507853321604012441600 (.linear a2h a2wr)))))
    (.join (.join (.join (.leaf 373838343931011661824 (.linear a2h a2wd))
    (.leaf 391894720673597104324608 (.linear a2h a2hm)))
    (.join (.leaf 100448864136311047454720 (.linear a2h a3a))
    (.leaf 146581970063341450690560 (.linear a2h a3d))))
    (.join (.join (.leaf 2069525876829648322560000 (.linear a2h a3e))
    (.leaf 22956135172008237334528 (.linear a2h a3w)))
    (.join (.leaf 144801490658595639918592 (.linear a2h a3hm))
    (.leaf 1484979850571558577766400 (.linear a2pm a3d))))))
def block33 : WeightedSum := (.join (.join (.join (.join (.leaf 98192268662534070861824 (.linear a2pm a3h))
    (.leaf 894591523066738756288512 (.linear a2pm a3hm)))
    (.join (.leaf 3839205246529360101376 (.linear a2pe a3d))
    (.leaf 19051682245238339928064 (.linear a2vm a2gm))))
    (.join (.join (.leaf 32742485372685466468352 (.linear a2vm a2mr))
    (.leaf 11700984809786137640960 (.linear a2vm a2md)))
    (.join (.leaf 370691264299850878943232 (.linear a2vm a3g))
    (.leaf 44817308526402617737216 (.linear a2wm a2me)))))
    (.join (.join (.join (.leaf 35653467335887178170368 (.linear a2wm a3g))
    (.leaf 29975067608037896224768 (.linear a2wm a3vm)))
    (.join (.leaf 111334680956994695725056 (.linear a2wm a3gm))
    (.leaf 10025766584650028810240 (.linear a2gm a3d))))
    (.join (.join (.leaf 102056780526317348061184 (.linear a2gm a3h))
    (.leaf 102056780526317348061184 (.linear a2gm a3hm)))
    (.join (.leaf 149535337572404690944 (.linear a2ge a3a))
    (.leaf 373838343931011661824 (.linear a2hm a2md))))))
def block34 : WeightedSum := (.join (.join (.join (.join (.leaf 851280752317353215131648 (.linear a2hm a3h))
    (.leaf 996082242975948905381888 (.linear a2hm a3hm)))
    (.join (.leaf 3693820243815905624064 (.linear a2md a3a))
    (.leaf 3693820243815906148352 (.linear a2me a3a))))
    (.join (.join (.leaf 2266382397911462066520064 (.linear a3a a3d))
    (.leaf 1388391338965054936580096 (.linear a3a a3e)))
    (.join (.leaf 246973793499729750917120 (.linear a3a a3w))
    (.leaf 1194988161219870565859328 (.linear a3a a3p)))))
    (.join (.join (.join (.leaf 1661507846332198017826816 (.linear a3a a3g))
    (.leaf 1544608075290150397018112 (.linear a3a a3h)))
    (.join (.leaf 848697517259002665238528 (.linear a3d a3pm))
    (.leaf 276114864634034061836288 (.linear a3d a3gm))))
    (.join (.join (.leaf 142876947578103349116928 (.linear a3d a3hm))
    (.leaf 734301494390646227599360 (.linear a3w a3hm)))
    (.join (.leaf 1697446480611299087613952 (.linear a3p a3hm))
    (.leaf 2373045329617693593042944 (.linear a3g a3pm))))))
def block35 : WeightedSum := (.join (.join (.join (.join (.leaf 279353374223101685923840 (.linear a3g a3hm))
    (.leaf 3110696596747213147734016 (.linear a3h a3pm)))
    (.join (.leaf 32428442988591011856384 (.linear a3h a3pl))
    (.leaf 4979205919102234263552 (.linear a3h a3pe))))
    (.join (.join (.leaf 337732233885618913935360 (.linear a3h a3wr))
    (.leaf 39447188043282151112704 (.linear a3h a3wd)))
    (.join (.leaf 1005275586292378809401344 (.linear a3h a3gm))
    (.leaf 1543757117566932484096 (.linear a3h a3gl)))))
    (.join (.join (.join (.leaf 204871729476169367552000 (.linear a3h a3hm))
    (.leaf 569126088394107187625984 (.linear a3pm a3wm)))
    (.join (.leaf 134590724839094278422528 (.linear a3vm a3hm))
    (.leaf 216080230116746462232576 (.linear a3gm a3ml))))
    (.join (.join (.leaf 204871729476169367552000 (.linear a3hm a3hm))
    (.leaf 216080230116746462232576 (.linear a3hm a3mr)))
    (.join (.leaf 178767134768700164407296 (.geometric q0hw))
    (.leaf 4176410623779460874240 (.geometric q0mw))))))
def block36 : WeightedSum := (.join (.join (.join (.join (.leaf 94485868703023982706688 (.geometric q0pgw))
    (.leaf 26633834567836922544128 (.geometric q0pmw)))
    (.join (.leaf 152182761608569516195840 (.geometric q0vpw))
    (.leaf 171471807730229641740288 (.geometric q0vpg))))
    (.join (.join (.leaf 110378328242542813904896 (.geometric q0vmw))
    (.leaf 148793505739800854921216 (.geometric q0hpw)))
    (.join (.leaf 310219896077776035250176 (.geometric q0hmw))
    (.leaf 46295275257180574449664 (.geometric q0mgw)))))
    (.join (.join (.join (.leaf 1469806226987728128 (.geometric qM0))
    (.leaf 1320016476072549888 (.geometric qE0)))
    (.join (.leaf 177142793151386340032512 (.geometric q1hw))
    (.leaf 49554669035125068529664 (.geometric q1hg))))
    (.join (.join (.leaf 141835662130795736203264 (.geometric q1hm))
    (.leaf 127408137917615115862016 (.geometric q1pgw)))
    (.join (.leaf 130160870448045311918080 (.geometric q1hpg))
    (.leaf 6976593183423254757376 (.geometric q1hgw))))))
def block37 : WeightedSum := (.join (.join (.join (.join (.leaf 168808933499291826126848 (.geometric q1hmw))
    (.leaf 100547692902452677312512 (.geometric q1hmg)))
    (.join (.leaf 133491149073931059593216 (.geometric q1mpw))
    (.leaf 207406948954197230354432 (.geometric q1mpg))))
    (.join (.join (.leaf 7682729081054523392 (.geometric qM1))
    (.leaf 2494024744463949824 (.geometric qD1)))
    (.join (.leaf 5000379800294084608 (.geometric qE1))
    (.leaf 387812150644525653557248 (.geometric q2hw)))))
    (.join (.join (.join (.leaf 700181230783198669045760 (.geometric q2vpw))
    (.leaf 224303006358607036416 (.geometric q2vpg)))
    (.join (.leaf 30784362904508004564992 (.geometric q2vmw))
    (.leaf 3764134532892740026368 (.geometric q2hvg))))
    (.join (.join (.leaf 13659107277963599544320 (.geometric q2hvm))
    (.leaf 4833704691659089903616 (.geometric q2hwg)))
    (.join (.leaf 373838343931011661824 (.geometric q2hmw))
    (.leaf 13659107277963599544320 (.geometric q2mwg))))))
def block38 : WeightedSum := (.join (.join (.join (.leaf 297715440098184477540352 (.geometric q3hw))
    (.join (.leaf 36713309203807969738752 (.geometric q3hg))
    (.leaf 151071895123122500665344 (.geometric q3hpw))))
    (.join (.leaf 131835851645427419971584 (.geometric q3hpg))
    (.join (.leaf 216080230116746462232576 (.geometric q3hmg))
    (.leaf 366504670668090599538688 (.square [(18,-1),(23,1)])))))
    (.join (.join (.leaf 190432098869355613257728 (.square [(8,2),(13,-1),(23,2)]))
    (.join (.leaf 19447769766660373741568 (.square [(13,-1),(20,2),(23,2)]))
    (.leaf 69409491059663200845824 (.square [(8,1),(13,-1),(26,1)]))))
    (.join (.join (.leaf 75598008935297467809792 (.square [(11,1),(18,-3),(34,1)]))
    (.leaf 86129037765231205416960 (.square [(18,-4),(34,1),(35,2)])))
    (.join (.leaf 28137733539303413252096 (.square [(0,1),(13,-4),(25,3)]))
    (.leaf 31679800411944755658752 (.square [(13,-2),(18,-1),(25,3)]))))))
def proofData : WeightedSum := (.join (.join (.join (.join (.join block0
    block1)
    (.join block2
    block3))
    (.join (.join block4
    block5)
    (.join block6
    (.join block7
    block8))))
    (.join (.join (.join block9
    block10)
    (.join block11
    (.join block12
    block13)))
    (.join (.join block14
    block15)
    (.join block16
    (.join block17
    block18)))))
    (.join (.join (.join (.join block19
    block20)
    (.join block21
    (.join block22
    block23)))
    (.join (.join block24
    block25)
    (.join block26
    (.join block27
    block28))))
    (.join (.join (.join block29
    block30)
    (.join block31
    (.join block32
    block33)))
    (.join (.join block34
    block35)
    (.join block36
    (.join block37
    block38))))))

theorem check : proofData.tree.bound true = -6233119534680082430560 := by
  decide +kernel

theorem no_bad_data (x : Env) (h0 : x 0 = 1) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (h : proofData.valid x) : False :=
  impossible proofData (by rw [check]; norm_num) x h0 box h

end KuperbergQuadrilateral.Cert.Data

namespace KuperbergQuadrilateral.Cert.Data
set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
/-- Evaluate sparse forms at the forty coordinates and the constant term. -/
local macro "read_row " one:term:max src:ident : tactic =>
  `(tactic|
    norm_num [quad, lin, ($one:term), pt, cross, height, width, base, scale, supZ,
      endZ, total, u, m, p, d, e, v, w, g, h, J,
      show X 0 = 1 by rfl, show Y 0 = 3 by rfl, show X 1 = 0 by rfl, show Y 1 = 2 by rfl,
      show X 2 = 3 by rfl, show Y 2 = 1 by rfl, show X 3 = 2 by rfl, show Y 3 = 0 by rfl]
      at $src:ident ⊢)

private theorem Ha01 {x : Env} (geom : Feasible x) : 0 ≤ lin x a01 := by
  have src := geom.ord01
  unfold a01
  read_row geom.one src
  linarith only [src]
private theorem Ha02 {x : Env} (geom : Feasible x) : 0 ≤ lin x a02 := by
  have src := geom.ord02
  unfold a02
  read_row geom.one src
  linarith only [src]
private theorem Ha0a {x : Env} (geom : Feasible x) : 0 ≤ lin x a0a := by
  have src := geom.area 0 (by decide)
  unfold a0a
  read_row geom.one src
  linarith only [src]
private theorem Ha0d {x : Env} (geom : Feasible x) : 0 ≤ lin x a0d := by
  have src := (geom.box 13).1
  unfold a0d
  read_row geom.one src
  linarith only [src]
private theorem Ha0e {x : Env} (geom : Feasible x) : 0 ≤ lin x a0e := by
  have src := (geom.box 17).1
  unfold a0e
  read_row geom.one src
  linarith only [src]
private theorem Ha0g {x : Env} (geom : Feasible x) : 0 ≤ lin x a0g := by
  have src := geom.gp 0 (by decide)
  unfold a0g
  read_row geom.one src
  linarith only [src]
private theorem Ha0ge {x : Env} (geom : Feasible x) : 0 ≤ lin x a0ge := by
  have src := geom.es 0 (by decide) .G
  unfold a0ge
  read_row geom.one src
  linarith only [src]
private theorem Ha0gl {x : Env} (geom : Feasible x) : 0 ≤ lin x a0gl := by
  have src := geom.left 0 (by decide) .G
  unfold a0gl
  read_row geom.one src
  linarith only [src]
private theorem Ha0gm {x : Env} (geom : Feasible x) : 0 ≤ lin x a0gm := by
  have src := geom.below 0 (by decide) .G
  unfold a0gm
  read_row geom.one src
  linarith only [src]
private theorem Ha0h {x : Env} (geom : Feasible x) : 0 ≤ lin x a0h := by
  have src := geom.hp 0 (by decide)
  unfold a0h
  read_row geom.one src
  linarith only [src]
private theorem Ha0hd {x : Env} (geom : Feasible x) : 0 ≤ lin x a0hd := by
  have src := geom.ds 0 (by decide) .H
  unfold a0hd
  read_row geom.one src
  linarith only [src]
private theorem Ha0hm {x : Env} (geom : Feasible x) : 0 ≤ lin x a0hm := by
  have src := geom.below 0 (by decide) .H
  unfold a0hm
  read_row geom.one src
  linarith only [src]
private theorem Ha0hr {x : Env} (geom : Feasible x) : 0 ≤ lin x a0hr := by
  have src := geom.right 0 (by decide) .H
  unfold a0hr
  read_row geom.one src
  linarith only [src]
private theorem Ha0md {x : Env} (geom : Feasible x) : 0 ≤ lin x a0md := by
  have src := geom.ds 0 (by decide) .M
  unfold a0md
  read_row geom.one src
  linarith only [src]
private theorem Ha0me {x : Env} (geom : Feasible x) : 0 ≤ lin x a0me := by
  have src := geom.es 0 (by decide) .M
  unfold a0me
  read_row geom.one src
  linarith only [src]
private theorem Ha0ml {x : Env} (geom : Feasible x) : 0 ≤ lin x a0ml := by
  have src := geom.left 0 (by decide) .M
  unfold a0ml
  read_row geom.one src
  linarith only [src]
private theorem Ha0mr {x : Env} (geom : Feasible x) : 0 ≤ lin x a0mr := by
  have src := geom.right 0 (by decide) .M
  unfold a0mr
  read_row geom.one src
  linarith only [src]
private theorem Ha0p {x : Env} (geom : Feasible x) : 0 ≤ lin x a0p := by
  have src := (geom.box 9).1
  unfold a0p
  read_row geom.one src
  linarith only [src]
private theorem Ha0pd {x : Env} (geom : Feasible x) : 0 ≤ lin x a0pd := by
  have src := geom.ds 0 (by decide) .P
  unfold a0pd
  read_row geom.one src
  linarith only [src]
private theorem Ha0pe {x : Env} (geom : Feasible x) : 0 ≤ lin x a0pe := by
  have src := geom.es 0 (by decide) .P
  unfold a0pe
  read_row geom.one src
  linarith only [src]
private theorem Ha0pm {x : Env} (geom : Feasible x) : 0 ≤ lin x a0pm := by
  have src := geom.below 0 (by decide) .P
  unfold a0pm
  read_row geom.one src
  linarith only [src]
private theorem Ha0pr {x : Env} (geom : Feasible x) : 0 ≤ lin x a0pr := by
  have src := geom.right 0 (by decide) .P
  unfold a0pr
  read_row geom.one src
  linarith only [src]
private theorem Ha0r {x : Env} (geom : Feasible x) : 0 ≤ lin x a0r := by
  have src := (geom.box 21).1
  unfold a0r
  read_row geom.one src
  linarith only [src]
private theorem Ha0ve {x : Env} (geom : Feasible x) : 0 ≤ lin x a0ve := by
  have src := geom.es 0 (by decide) .V
  unfold a0ve
  read_row geom.one src
  linarith only [src]
private theorem Ha0vl {x : Env} (geom : Feasible x) : 0 ≤ lin x a0vl := by
  have src := geom.left 0 (by decide) .V
  unfold a0vl
  read_row geom.one src
  linarith only [src]
private theorem Ha0w {x : Env} (geom : Feasible x) : 0 ≤ lin x a0w := by
  have src := (geom.box 25).1
  unfold a0w
  read_row geom.one src
  linarith only [src]
private theorem Ha0wd {x : Env} (geom : Feasible x) : 0 ≤ lin x a0wd := by
  have src := geom.ds 0 (by decide) .W
  unfold a0wd
  read_row geom.one src
  linarith only [src]
private theorem Ha0we {x : Env} (geom : Feasible x) : 0 ≤ lin x a0we := by
  have src := geom.es 0 (by decide) .W
  unfold a0we
  read_row geom.one src
  linarith only [src]
private theorem Ha0wm {x : Env} (geom : Feasible x) : 0 ≤ lin x a0wm := by
  have src := geom.below 0 (by decide) .W
  unfold a0wm
  read_row geom.one src
  linarith only [src]
private theorem Ha0wr {x : Env} (geom : Feasible x) : 0 ≤ lin x a0wr := by
  have src := geom.right 0 (by decide) .W
  unfold a0wr
  read_row geom.one src
  linarith only [src]
private theorem Ha1 {x : Env} (geom : Feasible x) : 0 ≤ lin x a1 := by
  simp [lin,a1,geom.one]
private theorem Ha13 {x : Env} (geom : Feasible x) : 0 ≤ lin x a13 := by
  have src := geom.ord13
  unfold a13
  read_row geom.one src
  linarith only [src]
private theorem Ha1a {x : Env} (geom : Feasible x) : 0 ≤ lin x a1a := by
  have src := geom.area 1 (by decide)
  unfold a1a
  read_row geom.one src
  linarith only [src]
private theorem Ha1d {x : Env} (geom : Feasible x) : 0 ≤ lin x a1d := by
  have src := (geom.box 14).1
  unfold a1d
  read_row geom.one src
  linarith only [src]
private theorem Ha1e {x : Env} (geom : Feasible x) : 0 ≤ lin x a1e := by
  have src := (geom.box 18).1
  unfold a1e
  read_row geom.one src
  linarith only [src]
private theorem Ha1g {x : Env} (geom : Feasible x) : 0 ≤ lin x a1g := by
  have src := geom.gp 1 (by decide)
  unfold a1g
  read_row geom.one src
  linarith only [src]
private theorem Ha1ge {x : Env} (geom : Feasible x) : 0 ≤ lin x a1ge := by
  have src := geom.es 1 (by decide) .G
  unfold a1ge
  read_row geom.one src
  linarith only [src]
private theorem Ha1gm {x : Env} (geom : Feasible x) : 0 ≤ lin x a1gm := by
  have src := geom.below 1 (by decide) .G
  unfold a1gm
  read_row geom.one src
  linarith only [src]
private theorem Ha1h {x : Env} (geom : Feasible x) : 0 ≤ lin x a1h := by
  have src := geom.hp 1 (by decide)
  unfold a1h
  read_row geom.one src
  linarith only [src]
private theorem Ha1hd {x : Env} (geom : Feasible x) : 0 ≤ lin x a1hd := by
  have src := geom.ds 1 (by decide) .H
  unfold a1hd
  read_row geom.one src
  linarith only [src]
private theorem Ha1hm {x : Env} (geom : Feasible x) : 0 ≤ lin x a1hm := by
  have src := geom.below 1 (by decide) .H
  unfold a1hm
  read_row geom.one src
  linarith only [src]
private theorem Ha1hr {x : Env} (geom : Feasible x) : 0 ≤ lin x a1hr := by
  have src := geom.right 1 (by decide) .H
  unfold a1hr
  read_row geom.one src
  linarith only [src]
private theorem Ha1md {x : Env} (geom : Feasible x) : 0 ≤ lin x a1md := by
  have src := geom.ds 1 (by decide) .M
  unfold a1md
  read_row geom.one src
  linarith only [src]
private theorem Ha1me {x : Env} (geom : Feasible x) : 0 ≤ lin x a1me := by
  have src := geom.es 1 (by decide) .M
  unfold a1me
  read_row geom.one src
  linarith only [src]
private theorem Ha1ml {x : Env} (geom : Feasible x) : 0 ≤ lin x a1ml := by
  have src := geom.left 1 (by decide) .M
  unfold a1ml
  read_row geom.one src
  linarith only [src]
private theorem Ha1mr {x : Env} (geom : Feasible x) : 0 ≤ lin x a1mr := by
  have src := geom.right 1 (by decide) .M
  unfold a1mr
  read_row geom.one src
  linarith only [src]
private theorem Ha1p {x : Env} (geom : Feasible x) : 0 ≤ lin x a1p := by
  have src := (geom.box 10).1
  unfold a1p
  read_row geom.one src
  linarith only [src]
private theorem Ha1pd {x : Env} (geom : Feasible x) : 0 ≤ lin x a1pd := by
  have src := geom.ds 1 (by decide) .P
  unfold a1pd
  read_row geom.one src
  linarith only [src]
private theorem Ha1pe {x : Env} (geom : Feasible x) : 0 ≤ lin x a1pe := by
  have src := geom.es 1 (by decide) .P
  unfold a1pe
  read_row geom.one src
  linarith only [src]
private theorem Ha1pm {x : Env} (geom : Feasible x) : 0 ≤ lin x a1pm := by
  have src := geom.below 1 (by decide) .P
  unfold a1pm
  read_row geom.one src
  linarith only [src]
private theorem Ha1ve {x : Env} (geom : Feasible x) : 0 ≤ lin x a1ve := by
  have src := geom.es 1 (by decide) .V
  unfold a1ve
  read_row geom.one src
  linarith only [src]
private theorem Ha1vm {x : Env} (geom : Feasible x) : 0 ≤ lin x a1vm := by
  have src := geom.below 1 (by decide) .V
  unfold a1vm
  read_row geom.one src
  linarith only [src]
private theorem Ha1w {x : Env} (geom : Feasible x) : 0 ≤ lin x a1w := by
  have src := (geom.box 26).1
  unfold a1w
  read_row geom.one src
  linarith only [src]
private theorem Ha1wd {x : Env} (geom : Feasible x) : 0 ≤ lin x a1wd := by
  have src := geom.ds 1 (by decide) .W
  unfold a1wd
  read_row geom.one src
  linarith only [src]
private theorem Ha1wm {x : Env} (geom : Feasible x) : 0 ≤ lin x a1wm := by
  have src := geom.below 1 (by decide) .W
  unfold a1wm
  read_row geom.one src
  linarith only [src]
private theorem Ha1wr {x : Env} (geom : Feasible x) : 0 ≤ lin x a1wr := by
  have src := geom.right 1 (by decide) .W
  unfold a1wr
  read_row geom.one src
  linarith only [src]
private theorem Ha2a {x : Env} (geom : Feasible x) : 0 ≤ lin x a2a := by
  have src := geom.area 2 (by decide)
  unfold a2a
  read_row geom.one src
  linarith only [src]
private theorem Ha2d {x : Env} (geom : Feasible x) : 0 ≤ lin x a2d := by
  have src := (geom.box 15).1
  unfold a2d
  read_row geom.one src
  linarith only [src]
private theorem Ha2e {x : Env} (geom : Feasible x) : 0 ≤ lin x a2e := by
  have src := (geom.box 19).1
  unfold a2e
  read_row geom.one src
  linarith only [src]
private theorem Ha2g {x : Env} (geom : Feasible x) : 0 ≤ lin x a2g := by
  have src := geom.gp 2 (by decide)
  unfold a2g
  read_row geom.one src
  linarith only [src]
private theorem Ha2ge {x : Env} (geom : Feasible x) : 0 ≤ lin x a2ge := by
  have src := geom.es 2 (by decide) .G
  unfold a2ge
  read_row geom.one src
  linarith only [src]
private theorem Ha2gm {x : Env} (geom : Feasible x) : 0 ≤ lin x a2gm := by
  have src := geom.below 2 (by decide) .G
  unfold a2gm
  read_row geom.one src
  linarith only [src]
private theorem Ha2h {x : Env} (geom : Feasible x) : 0 ≤ lin x a2h := by
  have src := geom.hp 2 (by decide)
  unfold a2h
  read_row geom.one src
  linarith only [src]
private theorem Ha2hd {x : Env} (geom : Feasible x) : 0 ≤ lin x a2hd := by
  have src := geom.ds 2 (by decide) .H
  unfold a2hd
  read_row geom.one src
  linarith only [src]
private theorem Ha2hm {x : Env} (geom : Feasible x) : 0 ≤ lin x a2hm := by
  have src := geom.below 2 (by decide) .H
  unfold a2hm
  read_row geom.one src
  linarith only [src]
private theorem Ha2md {x : Env} (geom : Feasible x) : 0 ≤ lin x a2md := by
  have src := geom.ds 2 (by decide) .M
  unfold a2md
  read_row geom.one src
  linarith only [src]
private theorem Ha2me {x : Env} (geom : Feasible x) : 0 ≤ lin x a2me := by
  have src := geom.es 2 (by decide) .M
  unfold a2me
  read_row geom.one src
  linarith only [src]
private theorem Ha2mr {x : Env} (geom : Feasible x) : 0 ≤ lin x a2mr := by
  have src := geom.right 2 (by decide) .M
  unfold a2mr
  read_row geom.one src
  linarith only [src]
private theorem Ha2p {x : Env} (geom : Feasible x) : 0 ≤ lin x a2p := by
  have src := (geom.box 11).1
  unfold a2p
  read_row geom.one src
  linarith only [src]
private theorem Ha2pd {x : Env} (geom : Feasible x) : 0 ≤ lin x a2pd := by
  have src := geom.ds 2 (by decide) .P
  unfold a2pd
  read_row geom.one src
  linarith only [src]
private theorem Ha2pe {x : Env} (geom : Feasible x) : 0 ≤ lin x a2pe := by
  have src := geom.es 2 (by decide) .P
  unfold a2pe
  read_row geom.one src
  linarith only [src]
private theorem Ha2pm {x : Env} (geom : Feasible x) : 0 ≤ lin x a2pm := by
  have src := geom.below 2 (by decide) .P
  unfold a2pm
  read_row geom.one src
  linarith only [src]
private theorem Ha2r {x : Env} (geom : Feasible x) : 0 ≤ lin x a2r := by
  have src := (geom.box 23).1
  unfold a2r
  read_row geom.one src
  linarith only [src]
private theorem Ha2u {x : Env} (geom : Feasible x) : 0 ≤ lin x a2u := by
  have src := (geom.box 3).2
  unfold a2u
  read_row geom.one src
  linarith only [src]
private theorem Ha2ve {x : Env} (geom : Feasible x) : 0 ≤ lin x a2ve := by
  have src := geom.es 2 (by decide) .V
  unfold a2ve
  read_row geom.one src
  linarith only [src]
private theorem Ha2vl {x : Env} (geom : Feasible x) : 0 ≤ lin x a2vl := by
  have src := geom.left 2 (by decide) .V
  unfold a2vl
  read_row geom.one src
  linarith only [src]
private theorem Ha2vm {x : Env} (geom : Feasible x) : 0 ≤ lin x a2vm := by
  have src := geom.below 2 (by decide) .V
  unfold a2vm
  read_row geom.one src
  linarith only [src]
private theorem Ha2w {x : Env} (geom : Feasible x) : 0 ≤ lin x a2w := by
  have src := (geom.box 27).1
  unfold a2w
  read_row geom.one src
  linarith only [src]
private theorem Ha2wd {x : Env} (geom : Feasible x) : 0 ≤ lin x a2wd := by
  have src := geom.ds 2 (by decide) .W
  unfold a2wd
  read_row geom.one src
  linarith only [src]
private theorem Ha2wm {x : Env} (geom : Feasible x) : 0 ≤ lin x a2wm := by
  have src := geom.below 2 (by decide) .W
  unfold a2wm
  read_row geom.one src
  linarith only [src]
private theorem Ha2wr {x : Env} (geom : Feasible x) : 0 ≤ lin x a2wr := by
  have src := geom.right 2 (by decide) .W
  unfold a2wr
  read_row geom.one src
  linarith only [src]
private theorem Ha3a {x : Env} (geom : Feasible x) : 0 ≤ lin x a3a := by
  have src := geom.area 3 (by decide)
  unfold a3a
  read_row geom.one src
  linarith only [src]
private theorem Ha3d {x : Env} (geom : Feasible x) : 0 ≤ lin x a3d := by
  have src := (geom.box 16).1
  unfold a3d
  read_row geom.one src
  linarith only [src]
private theorem Ha3e {x : Env} (geom : Feasible x) : 0 ≤ lin x a3e := by
  have src := (geom.box 20).1
  unfold a3e
  read_row geom.one src
  linarith only [src]
private theorem Ha3g {x : Env} (geom : Feasible x) : 0 ≤ lin x a3g := by
  have src := geom.gp 3 (by decide)
  unfold a3g
  read_row geom.one src
  linarith only [src]
private theorem Ha3gl {x : Env} (geom : Feasible x) : 0 ≤ lin x a3gl := by
  have src := geom.left 3 (by decide) .G
  unfold a3gl
  read_row geom.one src
  linarith only [src]
private theorem Ha3gm {x : Env} (geom : Feasible x) : 0 ≤ lin x a3gm := by
  have src := geom.below 3 (by decide) .G
  unfold a3gm
  read_row geom.one src
  linarith only [src]
private theorem Ha3h {x : Env} (geom : Feasible x) : 0 ≤ lin x a3h := by
  have src := geom.hp 3 (by decide)
  unfold a3h
  read_row geom.one src
  linarith only [src]
private theorem Ha3hm {x : Env} (geom : Feasible x) : 0 ≤ lin x a3hm := by
  have src := geom.below 3 (by decide) .H
  unfold a3hm
  read_row geom.one src
  linarith only [src]
private theorem Ha3ml {x : Env} (geom : Feasible x) : 0 ≤ lin x a3ml := by
  have src := geom.left 3 (by decide) .M
  unfold a3ml
  read_row geom.one src
  linarith only [src]
private theorem Ha3mr {x : Env} (geom : Feasible x) : 0 ≤ lin x a3mr := by
  have src := geom.right 3 (by decide) .M
  unfold a3mr
  read_row geom.one src
  linarith only [src]
private theorem Ha3p {x : Env} (geom : Feasible x) : 0 ≤ lin x a3p := by
  have src := (geom.box 12).1
  unfold a3p
  read_row geom.one src
  linarith only [src]
private theorem Ha3pd {x : Env} (geom : Feasible x) : 0 ≤ lin x a3pd := by
  have src := geom.ds 3 (by decide) .P
  unfold a3pd
  read_row geom.one src
  linarith only [src]
private theorem Ha3pe {x : Env} (geom : Feasible x) : 0 ≤ lin x a3pe := by
  have src := geom.es 3 (by decide) .P
  unfold a3pe
  read_row geom.one src
  linarith only [src]
private theorem Ha3pl {x : Env} (geom : Feasible x) : 0 ≤ lin x a3pl := by
  have src := geom.left 3 (by decide) .P
  unfold a3pl
  read_row geom.one src
  linarith only [src]
private theorem Ha3pm {x : Env} (geom : Feasible x) : 0 ≤ lin x a3pm := by
  have src := geom.below 3 (by decide) .P
  unfold a3pm
  read_row geom.one src
  linarith only [src]
private theorem Ha3vm {x : Env} (geom : Feasible x) : 0 ≤ lin x a3vm := by
  have src := geom.below 3 (by decide) .V
  unfold a3vm
  read_row geom.one src
  linarith only [src]
private theorem Ha3w {x : Env} (geom : Feasible x) : 0 ≤ lin x a3w := by
  have src := (geom.box 28).1
  unfold a3w
  read_row geom.one src
  linarith only [src]
private theorem Ha3wd {x : Env} (geom : Feasible x) : 0 ≤ lin x a3wd := by
  have src := geom.ds 3 (by decide) .W
  unfold a3wd
  read_row geom.one src
  linarith only [src]
private theorem Ha3wm {x : Env} (geom : Feasible x) : 0 ≤ lin x a3wm := by
  have src := geom.below 3 (by decide) .W
  unfold a3wm
  read_row geom.one src
  linarith only [src]
private theorem Ha3wr {x : Env} (geom : Feasible x) : 0 ≤ lin x a3wr := by
  have src := geom.right 3 (by decide) .W
  unfold a3wr
  read_row geom.one src
  linarith only [src]
private theorem HaB {x : Env} (geom : Feasible x) (budgetH : total x ≤ 43/25) : 0 ≤ lin x aB := by
  have src := budgetH
  unfold aB
  read_row geom.one src
  linarith only [src]
private theorem HaD02 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aD02 := by
  have src := tangent_row geom bad .D 0 (by decide) 475
  unfold aD02
  read_row geom.one src
  linarith only [src]
private theorem HaD10 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aD10 := by
  have src := tangent_row geom bad .D 1 (by decide) 425
  unfold aD10
  read_row geom.one src
  linarith only [src]
private theorem HaD11 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aD11 := by
  have src := tangent_row geom bad .D 1 (by decide) 450
  unfold aD11
  read_row geom.one src
  linarith only [src]
private theorem HaD12 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aD12 := by
  have src := tangent_row geom bad .D 1 (by decide) 475
  unfold aD12
  read_row geom.one src
  linarith only [src]
private theorem HaE01 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aE01 := by
  have src := tangent_row geom bad .E 0 (by decide) 450
  unfold aE01
  read_row geom.one src
  linarith only [src]
private theorem HaE02 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aE02 := by
  have src := tangent_row geom bad .E 0 (by decide) 475
  unfold aE02
  read_row geom.one src
  linarith only [src]
private theorem HaE10 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aE10 := by
  have src := tangent_row geom bad .E 1 (by decide) 425
  unfold aE10
  read_row geom.one src
  linarith only [src]
private theorem HaE11 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aE11 := by
  have src := tangent_row geom bad .E 1 (by decide) 450
  unfold aE11
  read_row geom.one src
  linarith only [src]
private theorem HaE12 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aE12 := by
  have src := tangent_row geom bad .E 1 (by decide) 475
  unfold aE12
  read_row geom.one src
  linarith only [src]
private theorem HaM00 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aM00 := by
  have src := tangent_row geom bad .M 0 (by decide) 257
  unfold aM00
  read_row geom.one src
  linarith only [src]
private theorem HaM01 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aM01 := by
  have src := tangent_row geom bad .M 0 (by decide) 282
  unfold aM01
  read_row geom.one src
  linarith only [src]
private theorem HaM02 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aM02 := by
  have src := tangent_row geom bad .M 0 (by decide) 307
  unfold aM02
  read_row geom.one src
  linarith only [src]
private theorem HaM10 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aM10 := by
  have src := tangent_row geom bad .M 1 (by decide) 257
  unfold aM10
  read_row geom.one src
  linarith only [src]
private theorem HaM11 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aM11 := by
  have src := tangent_row geom bad .M 1 (by decide) 282
  unfold aM11
  read_row geom.one src
  linarith only [src]
private theorem HaM12 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ lin x aM12 := by
  have src := tangent_row geom bad .M 1 (by decide) 307
  unfold aM12
  read_row geom.one src
  linarith only [src]
private theorem Hq0hw {x : Env} (geom : Feasible x) : 0 ≤ quad x q0hw := by
  have src := geom.pair 0 (by decide) .H .W .r0HW
  unfold q0hw
  read_row geom.one src
  linarith only [src]
private theorem Hq0mw {x : Env} (geom : Feasible x) : 0 ≤ quad x q0mw := by
  have src := geom.pair 0 (by decide) .M .W .r0MW
  unfold q0mw
  read_row geom.one src
  linarith only [src]
private theorem Hq0pgw {x : Env} (geom : Feasible x) : 0 ≤ quad x q0pgw := by
  have src := geom.triple 0 (by decide) .P .G .W .r0PGW
  unfold q0pgw
  read_row geom.one src
  linarith only [src]
private theorem Hq0pmw {x : Env} (geom : Feasible x) : 0 ≤ quad x q0pmw := by
  have src := geom.triple 0 (by decide) .P .M .W .r0PMW
  unfold q0pmw
  read_row geom.one src
  linarith only [src]
private theorem Hq0vpw {x : Env} (geom : Feasible x) : 0 ≤ quad x q0vpw := by
  have src := geom.triple 0 (by decide) .V .P .W .r0VPW
  unfold q0vpw
  read_row geom.one src
  linarith only [src]
private theorem Hq0vpg {x : Env} (geom : Feasible x) : 0 ≤ quad x q0vpg := by
  have src := geom.triple 0 (by decide) .V .P .G .r0VPG
  unfold q0vpg
  read_row geom.one src
  linarith only [src]
private theorem Hq0vmw {x : Env} (geom : Feasible x) : 0 ≤ quad x q0vmw := by
  have src := geom.triple 0 (by decide) .V .M .W .r0VMW
  unfold q0vmw
  read_row geom.one src
  linarith only [src]
private theorem Hq0hpw {x : Env} (geom : Feasible x) : 0 ≤ quad x q0hpw := by
  have src := geom.triple 0 (by decide) .H .P .W .r0HPW
  unfold q0hpw
  read_row geom.one src
  linarith only [src]
private theorem Hq0hmw {x : Env} (geom : Feasible x) : 0 ≤ quad x q0hmw := by
  have src := geom.triple 0 (by decide) .H .M .W .r0HMW
  unfold q0hmw
  read_row geom.one src
  linarith only [src]
private theorem Hq0mgw {x : Env} (geom : Feasible x) : 0 ≤ quad x q0mgw := by
  have src := geom.triple 0 (by decide) .M .G .W .r0MGW
  unfold q0mgw
  read_row geom.one src
  linarith only [src]
private theorem HqM0 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ quad x qM0 := by
  have src := product_row bad .M 0 (by decide)
  unfold qM0
  read_row geom.one src
  linarith only [src]
private theorem HqE0 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ quad x qE0 := by
  have src := product_row bad .E 0 (by decide)
  unfold qE0
  read_row geom.one src
  linarith only [src]
private theorem Hq1hw {x : Env} (geom : Feasible x) : 0 ≤ quad x q1hw := by
  have src := geom.pair 1 (by decide) .H .W .r1HW
  unfold q1hw
  read_row geom.one src
  linarith only [src]
private theorem Hq1hg {x : Env} (geom : Feasible x) : 0 ≤ quad x q1hg := by
  have src := geom.pair 1 (by decide) .H .G .r1HG
  unfold q1hg
  read_row geom.one src
  linarith only [src]
private theorem Hq1hm {x : Env} (geom : Feasible x) : 0 ≤ quad x q1hm := by
  have src := geom.pair 1 (by decide) .H .M .r1HM
  unfold q1hm
  read_row geom.one src
  linarith only [src]
private theorem Hq1pgw {x : Env} (geom : Feasible x) : 0 ≤ quad x q1pgw := by
  have src := geom.triple 1 (by decide) .P .G .W .r1PGW
  unfold q1pgw
  read_row geom.one src
  linarith only [src]
private theorem Hq1hpg {x : Env} (geom : Feasible x) : 0 ≤ quad x q1hpg := by
  have src := geom.triple 1 (by decide) .H .P .G .r1HPG
  unfold q1hpg
  read_row geom.one src
  linarith only [src]
private theorem Hq1hgw {x : Env} (geom : Feasible x) : 0 ≤ quad x q1hgw := by
  have src := geom.triple 1 (by decide) .H .G .W .r1HGW
  unfold q1hgw
  read_row geom.one src
  linarith only [src]
private theorem Hq1hmw {x : Env} (geom : Feasible x) : 0 ≤ quad x q1hmw := by
  have src := geom.triple 1 (by decide) .H .M .W .r1HMW
  unfold q1hmw
  read_row geom.one src
  linarith only [src]
private theorem Hq1hmg {x : Env} (geom : Feasible x) : 0 ≤ quad x q1hmg := by
  have src := geom.triple 1 (by decide) .H .M .G .r1HMG
  unfold q1hmg
  read_row geom.one src
  linarith only [src]
private theorem Hq1mpw {x : Env} (geom : Feasible x) : 0 ≤ quad x q1mpw := by
  have src := geom.triple 1 (by decide) .M .P .W .r1MPW
  unfold q1mpw
  read_row geom.one src
  linarith only [src]
private theorem Hq1mpg {x : Env} (geom : Feasible x) : 0 ≤ quad x q1mpg := by
  have src := geom.triple 1 (by decide) .M .P .G .r1MPG
  unfold q1mpg
  read_row geom.one src
  linarith only [src]
private theorem HqM1 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ quad x qM1 := by
  have src := product_row bad .M 1 (by decide)
  unfold qM1
  read_row geom.one src
  linarith only [src]
private theorem HqD1 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ quad x qD1 := by
  have src := product_row bad .D 1 (by decide)
  unfold qD1
  read_row geom.one src
  linarith only [src]
private theorem HqE1 {x : Env} (geom : Feasible x) (bad : Bad x) : 0 ≤ quad x qE1 := by
  have src := product_row bad .E 1 (by decide)
  unfold qE1
  read_row geom.one src
  linarith only [src]
private theorem Hq2hw {x : Env} (geom : Feasible x) : 0 ≤ quad x q2hw := by
  have src := geom.pair 2 (by decide) .H .W .r2HW
  unfold q2hw
  read_row geom.one src
  linarith only [src]
private theorem Hq2vpw {x : Env} (geom : Feasible x) : 0 ≤ quad x q2vpw := by
  have src := geom.triple 2 (by decide) .V .P .W .r2VPW
  unfold q2vpw
  read_row geom.one src
  linarith only [src]
private theorem Hq2vpg {x : Env} (geom : Feasible x) : 0 ≤ quad x q2vpg := by
  have src := geom.triple 2 (by decide) .V .P .G .r2VPG
  unfold q2vpg
  read_row geom.one src
  linarith only [src]
private theorem Hq2vmw {x : Env} (geom : Feasible x) : 0 ≤ quad x q2vmw := by
  have src := geom.triple 2 (by decide) .V .M .W .r2VMW
  unfold q2vmw
  read_row geom.one src
  linarith only [src]
private theorem Hq2hvg {x : Env} (geom : Feasible x) : 0 ≤ quad x q2hvg := by
  have src := geom.triple 2 (by decide) .H .V .G .r2HVG
  unfold q2hvg
  read_row geom.one src
  linarith only [src]
private theorem Hq2hvm {x : Env} (geom : Feasible x) : 0 ≤ quad x q2hvm := by
  have src := geom.triple 2 (by decide) .H .V .M .r2HVM
  unfold q2hvm
  read_row geom.one src
  linarith only [src]
private theorem Hq2hwg {x : Env} (geom : Feasible x) : 0 ≤ quad x q2hwg := by
  have src := geom.triple 2 (by decide) .H .W .G .r2HWG
  unfold q2hwg
  read_row geom.one src
  linarith only [src]
private theorem Hq2hmw {x : Env} (geom : Feasible x) : 0 ≤ quad x q2hmw := by
  have src := geom.triple 2 (by decide) .H .M .W .r2HMW
  unfold q2hmw
  read_row geom.one src
  linarith only [src]
private theorem Hq2mwg {x : Env} (geom : Feasible x) : 0 ≤ quad x q2mwg := by
  have src := geom.triple 2 (by decide) .M .W .G .r2MWG
  unfold q2mwg
  read_row geom.one src
  linarith only [src]
private theorem Hq3hw {x : Env} (geom : Feasible x) : 0 ≤ quad x q3hw := by
  have src := geom.pair 3 (by decide) .H .W .r3HW
  unfold q3hw
  read_row geom.one src
  linarith only [src]
private theorem Hq3hg {x : Env} (geom : Feasible x) : 0 ≤ quad x q3hg := by
  have src := geom.pair 3 (by decide) .H .G .r3HG
  unfold q3hg
  read_row geom.one src
  linarith only [src]
private theorem Hq3hpw {x : Env} (geom : Feasible x) : 0 ≤ quad x q3hpw := by
  have src := geom.triple 3 (by decide) .H .P .W .r3HPW
  unfold q3hpw
  read_row geom.one src
  linarith only [src]
private theorem Hq3hpg {x : Env} (geom : Feasible x) : 0 ≤ quad x q3hpg := by
  have src := geom.triple 3 (by decide) .H .P .G .r3HPG
  unfold q3hpg
  read_row geom.one src
  linarith only [src]
private theorem Hq3hmg {x : Env} (geom : Feasible x) : 0 ≤ quad x q3hmg := by
  have src := geom.triple 3 (by decide) .H .M .G .r3HMG
  unfold q3hmg
  read_row geom.one src
  linarith only [src]
private theorem valid0 {x : Env} (geom : Feasible x) (budgetH : total x ≤ 43/25) : block0.valid x := by
  exact ⟨⟨⟨⟨⟨Ha1 geom,HaB geom budgetH⟩,
     ⟨HaB geom budgetH,Ha0a geom⟩⟩,
     ⟨⟨HaB geom budgetH,Ha0d geom⟩,
     ⟨HaB geom budgetH,Ha0e geom⟩⟩⟩,
     ⟨⟨⟨HaB geom budgetH,Ha0r geom⟩,
     ⟨HaB geom budgetH,Ha0w geom⟩⟩,
     ⟨⟨HaB geom budgetH,Ha0gl geom⟩,
     ⟨HaB geom budgetH,Ha0md geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨HaB geom budgetH,Ha0me geom⟩,
     ⟨HaB geom budgetH,Ha1a geom⟩⟩,
     ⟨⟨HaB geom budgetH,Ha1d geom⟩,
     ⟨HaB geom budgetH,Ha1e geom⟩⟩⟩,
     ⟨⟨⟨HaB geom budgetH,Ha1w geom⟩,
     ⟨HaB geom budgetH,Ha1p geom⟩⟩,
     ⟨⟨HaB geom budgetH,Ha1h geom⟩,
     ⟨HaB geom budgetH,Ha1wm geom⟩⟩⟩⟩⟩
private theorem valid1 {x : Env} (geom : Feasible x) (budgetH : total x ≤ 43/25) (bad : Bad x) : block1.valid x := by
  exact ⟨⟨⟨⟨⟨HaB geom budgetH,Ha1gm geom⟩,
     ⟨HaB geom budgetH,Ha1mr geom⟩⟩,
     ⟨⟨HaB geom budgetH,HaM10 geom bad⟩,
     ⟨HaB geom budgetH,Ha2u geom⟩⟩⟩,
     ⟨⟨⟨HaB geom budgetH,Ha2d geom⟩,
     ⟨HaB geom budgetH,Ha2e geom⟩⟩,
     ⟨⟨HaB geom budgetH,Ha2r geom⟩,
     ⟨HaB geom budgetH,Ha2w geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨HaB geom budgetH,Ha2p geom⟩,
     ⟨HaB geom budgetH,Ha2h geom⟩⟩,
     ⟨⟨HaB geom budgetH,Ha2ge geom⟩,
     ⟨HaB geom budgetH,Ha2md geom⟩⟩⟩,
     ⟨⟨⟨HaB geom budgetH,Ha2me geom⟩,
     ⟨HaB geom budgetH,Ha3d geom⟩⟩,
     ⟨⟨HaB geom budgetH,Ha3e geom⟩,
     ⟨HaB geom budgetH,Ha3w geom⟩⟩⟩⟩⟩
private theorem valid2 {x : Env} (geom : Feasible x) (budgetH : total x ≤ 43/25) (bad : Bad x) : block2.valid x := by
  exact ⟨⟨⟨⟨⟨HaB geom budgetH,Ha3p geom⟩,
     ⟨HaB geom budgetH,Ha3g geom⟩⟩,
     ⟨⟨HaB geom budgetH,Ha3h geom⟩,
     ⟨HaB geom budgetH,Ha3wm geom⟩⟩⟩,
     ⟨⟨⟨Ha01 geom,Ha13 geom⟩,
     ⟨Ha01 geom,Ha0vl geom⟩⟩,
     ⟨⟨Ha01 geom,Ha0ge geom⟩,
     ⟨Ha01 geom,Ha0hm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha01 geom,Ha0hd geom⟩,
     ⟨Ha01 geom,Ha0md geom⟩⟩,
     ⟨⟨Ha01 geom,HaM02 geom bad⟩,
     ⟨Ha01 geom,Ha1e geom⟩⟩⟩,
     ⟨⟨⟨Ha01 geom,Ha1g geom⟩,
     ⟨Ha01 geom,Ha1h geom⟩⟩,
     ⟨⟨Ha01 geom,Ha1wr geom⟩,
     ⟨Ha01 geom,HaE10 geom bad⟩⟩⟩⟩⟩
private theorem valid3 {x : Env} (geom : Feasible x) (bad : Bad x) : block3.valid x := by
  exact ⟨⟨⟨⟨⟨Ha01 geom,Ha2wm geom⟩,
     ⟨Ha01 geom,Ha3g geom⟩⟩,
     ⟨⟨Ha01 geom,Ha3h geom⟩,
     ⟨Ha01 geom,Ha3pm geom⟩⟩⟩,
     ⟨⟨⟨Ha02 geom,Ha0a geom⟩,
     ⟨Ha02 geom,Ha0pe geom⟩⟩,
     ⟨⟨Ha02 geom,Ha0wr geom⟩,
     ⟨Ha02 geom,Ha0gm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha02 geom,Ha0ge geom⟩,
     ⟨Ha02 geom,Ha0hm geom⟩⟩,
     ⟨⟨Ha02 geom,Ha0md geom⟩,
     ⟨Ha02 geom,Ha1a geom⟩⟩⟩,
     ⟨⟨⟨Ha02 geom,Ha1wr geom⟩,
     ⟨Ha02 geom,Ha1gm geom⟩⟩,
     ⟨⟨Ha02 geom,Ha1md geom⟩,
     ⟨Ha02 geom,HaM11 geom bad⟩⟩⟩⟩⟩
private theorem valid4 {x : Env} (geom : Feasible x) (bad : Bad x) : block4.valid x := by
  exact ⟨⟨⟨⟨⟨Ha02 geom,HaD11 geom bad⟩,
     ⟨Ha02 geom,Ha2d geom⟩⟩,
     ⟨⟨Ha02 geom,Ha2h geom⟩,
     ⟨Ha02 geom,Ha3d geom⟩⟩⟩,
     ⟨⟨⟨Ha02 geom,Ha3hm geom⟩,
     ⟨Ha13 geom,Ha0wr geom⟩⟩,
     ⟨⟨Ha13 geom,Ha0gm geom⟩,
     ⟨Ha13 geom,HaE02 geom bad⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha13 geom,Ha1gm geom⟩,
     ⟨Ha13 geom,Ha1hm geom⟩⟩,
     ⟨⟨Ha13 geom,Ha1md geom⟩,
     ⟨Ha13 geom,HaD11 geom bad⟩⟩⟩,
     ⟨⟨⟨Ha13 geom,HaE11 geom bad⟩,
     ⟨Ha13 geom,Ha2a geom⟩⟩,
     ⟨⟨Ha13 geom,Ha2vl geom⟩,
     ⟨Ha13 geom,Ha2hm geom⟩⟩⟩⟩⟩
private theorem valid5 {x : Env} (geom : Feasible x) (bad : Bad x) : block5.valid x := by
  exact ⟨⟨⟨⟨⟨Ha13 geom,Ha3d geom⟩,
     ⟨Ha13 geom,Ha3p geom⟩⟩,
     ⟨⟨Ha13 geom,Ha3g geom⟩,
     ⟨Ha13 geom,Ha3h geom⟩⟩⟩,
     ⟨⟨⟨Ha0a geom,Ha0a geom⟩,
     ⟨Ha0a geom,Ha0pe geom⟩⟩,
     ⟨⟨Ha0a geom,Ha0ve geom⟩,
     ⟨Ha0a geom,Ha0wr geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0a geom,Ha0wd geom⟩,
     ⟨Ha0a geom,Ha0ge geom⟩⟩,
     ⟨⟨Ha0a geom,Ha0md geom⟩,
     ⟨Ha0a geom,Ha0me geom⟩⟩⟩,
     ⟨⟨⟨Ha0a geom,HaM02 geom bad⟩,
     ⟨Ha0a geom,HaE02 geom bad⟩⟩,
     ⟨⟨Ha0a geom,Ha1a geom⟩,
     ⟨Ha0a geom,Ha1h geom⟩⟩⟩⟩⟩
private theorem valid6 {x : Env} (geom : Feasible x) (bad : Bad x) : block6.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0a geom,Ha1wm geom⟩,
     ⟨Ha0a geom,Ha1gm geom⟩⟩,
     ⟨⟨Ha0a geom,Ha1hm geom⟩,
     ⟨Ha0a geom,Ha1mr geom⟩⟩⟩,
     ⟨⟨⟨Ha0a geom,Ha1md geom⟩,
     ⟨Ha0a geom,HaM10 geom bad⟩⟩,
     ⟨⟨Ha0a geom,HaD10 geom bad⟩,
     ⟨Ha0a geom,HaD11 geom bad⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0a geom,HaE11 geom bad⟩,
     ⟨Ha0a geom,Ha2a geom⟩⟩,
     ⟨⟨Ha0a geom,Ha2h geom⟩,
     ⟨Ha0a geom,Ha2pd geom⟩⟩⟩,
     ⟨⟨⟨Ha0a geom,Ha2gm geom⟩,
     ⟨Ha0a geom,Ha3a geom⟩⟩,
     ⟨⟨Ha0a geom,Ha3d geom⟩,
     ⟨Ha0a geom,Ha3g geom⟩⟩⟩⟩⟩
private theorem valid7 {x : Env} (geom : Feasible x) (bad : Bad x) : block7.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0a geom,Ha3h geom⟩,
     ⟨Ha0a geom,Ha3wd geom⟩⟩,
     ⟨⟨Ha0d geom,Ha3a geom⟩,
     ⟨Ha0e geom,Ha0hm geom⟩⟩⟩,
     ⟨⟨⟨Ha0e geom,Ha2a geom⟩,
     ⟨Ha0e geom,Ha3a geom⟩⟩,
     ⟨⟨Ha0r geom,Ha3a geom⟩,
     ⟨Ha0w geom,Ha0md geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0w geom,Ha3a geom⟩,
     ⟨Ha0w geom,Ha3h geom⟩⟩,
     ⟨⟨Ha0p geom,Ha3h geom⟩,
     ⟨Ha0g geom,Ha0pr geom⟩⟩⟩,
     ⟨⟨⟨Ha0g geom,Ha0pd geom⟩,
     ⟨Ha0g geom,Ha0md geom⟩⟩,
     ⟨⟨Ha0g geom,HaM10 geom bad⟩,
     ⟨Ha0h geom,Ha0pd geom⟩⟩⟩⟩⟩
private theorem valid8 {x : Env} (geom : Feasible x) (bad : Bad x) : block8.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0h geom,Ha0wr geom⟩,
     ⟨Ha0h geom,Ha0md geom⟩⟩,
     ⟨⟨Ha0h geom,Ha0me geom⟩,
     ⟨Ha0h geom,HaM02 geom bad⟩⟩⟩,
     ⟨⟨⟨Ha0h geom,HaE02 geom bad⟩,
     ⟨Ha0h geom,HaE10 geom bad⟩⟩,
     ⟨⟨Ha0h geom,Ha3h geom⟩,
     ⟨Ha0h geom,Ha3hm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0pm geom,HaM01 geom bad⟩,
     ⟨Ha0pm geom,Ha1hm geom⟩⟩,
     ⟨⟨Ha0pm geom,HaD11 geom bad⟩,
     ⟨Ha0pm geom,Ha2wm geom⟩⟩⟩,
     ⟨⟨⟨Ha0pd geom,Ha0pe geom⟩,
     ⟨Ha0pd geom,Ha0wr geom⟩⟩,
     ⟨⟨Ha0pd geom,Ha0md geom⟩,
     ⟨Ha0pd geom,HaM01 geom bad⟩⟩⟩⟩⟩
private theorem valid9 {x : Env} (geom : Feasible x) (bad : Bad x) : block9.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0pd geom,HaE01 geom bad⟩,
     ⟨Ha0pd geom,Ha1g geom⟩⟩,
     ⟨⟨Ha0pd geom,Ha1pe geom⟩,
     ⟨Ha0pd geom,Ha1md geom⟩⟩⟩,
     ⟨⟨⟨Ha0pd geom,Ha1me geom⟩,
     ⟨Ha0pd geom,HaM11 geom bad⟩⟩,
     ⟨⟨Ha0pd geom,HaD11 geom bad⟩,
     ⟨Ha0pd geom,Ha2d geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0pd geom,Ha2h geom⟩,
     ⟨Ha0pd geom,Ha3wd geom⟩⟩,
     ⟨⟨Ha0pe geom,Ha0vl geom⟩,
     ⟨Ha0pe geom,Ha0ve geom⟩⟩⟩,
     ⟨⟨⟨Ha0pe geom,Ha0hm geom⟩,
     ⟨Ha0pe geom,Ha1a geom⟩⟩,
     ⟨⟨Ha0pe geom,Ha1h geom⟩,
     ⟨Ha0pe geom,Ha1pd geom⟩⟩⟩⟩⟩
private theorem valid10 {x : Env} (geom : Feasible x) (bad : Bad x) : block10.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0pe geom,Ha1wd geom⟩,
     ⟨Ha0pe geom,Ha1hm geom⟩⟩,
     ⟨⟨Ha0pe geom,Ha1ml geom⟩,
     ⟨Ha0pe geom,HaD10 geom bad⟩⟩⟩,
     ⟨⟨⟨Ha0pe geom,HaE12 geom bad⟩,
     ⟨Ha0pe geom,Ha2a geom⟩⟩,
     ⟨⟨Ha0pe geom,Ha2pm geom⟩,
     ⟨Ha0pe geom,Ha2gm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0pe geom,Ha2hm geom⟩,
     ⟨Ha0pe geom,Ha3a geom⟩⟩,
     ⟨⟨Ha0pe geom,Ha3pm geom⟩,
     ⟨Ha0pe geom,Ha3gm geom⟩⟩⟩,
     ⟨⟨⟨Ha0vl geom,Ha0md geom⟩,
     ⟨Ha0vl geom,HaD02 geom bad⟩⟩,
     ⟨⟨Ha0vl geom,Ha1ve geom⟩,
     ⟨Ha0vl geom,Ha1md geom⟩⟩⟩⟩⟩
private theorem valid11 {x : Env} (geom : Feasible x) (bad : Bad x) : block11.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0vl geom,Ha2hm geom⟩,
     ⟨Ha0vl geom,Ha3p geom⟩⟩,
     ⟨⟨Ha0vl geom,Ha3vm geom⟩,
     ⟨Ha0vl geom,Ha3gm geom⟩⟩⟩,
     ⟨⟨⟨Ha0ve geom,Ha1a geom⟩,
     ⟨Ha0ve geom,Ha1me geom⟩⟩,
     ⟨⟨Ha0ve geom,HaM10 geom bad⟩,
     ⟨Ha0ve geom,Ha2a geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0ve geom,Ha2h geom⟩,
     ⟨Ha0ve geom,Ha2vm geom⟩⟩,
     ⟨⟨Ha0ve geom,Ha2vl geom⟩,
     ⟨Ha0ve geom,Ha2ve geom⟩⟩⟩,
     ⟨⟨⟨Ha0ve geom,Ha3d geom⟩,
     ⟨Ha0ve geom,Ha3g geom⟩⟩,
     ⟨⟨Ha0ve geom,Ha3pm geom⟩,
     ⟨Ha0ve geom,Ha3hm geom⟩⟩⟩⟩⟩
private theorem valid12 {x : Env} (geom : Feasible x) (bad : Bad x) : block12.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0wm geom,Ha0me geom⟩,
     ⟨Ha0wm geom,HaE11 geom bad⟩⟩,
     ⟨⟨Ha0wr geom,Ha0hm geom⟩,
     ⟨Ha0wr geom,Ha0ml geom⟩⟩⟩,
     ⟨⟨⟨Ha0wr geom,Ha1a geom⟩,
     ⟨Ha0wr geom,Ha1h geom⟩⟩,
     ⟨⟨Ha0wr geom,Ha1hm geom⟩,
     ⟨Ha0wr geom,HaM10 geom bad⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0wr geom,Ha2wr geom⟩,
     ⟨Ha0wr geom,Ha2wd geom⟩⟩,
     ⟨⟨Ha0wr geom,Ha2gm geom⟩,
     ⟨Ha0wr geom,Ha2hm geom⟩⟩⟩,
     ⟨⟨⟨Ha0wr geom,Ha3gm geom⟩,
     ⟨Ha0wr geom,Ha3hm geom⟩⟩,
     ⟨⟨Ha0wd geom,Ha0gm geom⟩,
     ⟨Ha0wd geom,HaE02 geom bad⟩⟩⟩⟩⟩
private theorem valid13 {x : Env} (geom : Feasible x) (bad : Bad x) : block13.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0wd geom,Ha1a geom⟩,
     ⟨Ha0wd geom,HaM11 geom bad⟩⟩,
     ⟨⟨Ha0wd geom,HaD11 geom bad⟩,
     ⟨Ha0wd geom,HaE11 geom bad⟩⟩⟩,
     ⟨⟨⟨Ha0wd geom,Ha2a geom⟩,
     ⟨Ha0wd geom,Ha3g geom⟩⟩,
     ⟨⟨Ha0we geom,Ha0me geom⟩,
     ⟨Ha0gm geom,HaM11 geom bad⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0ge geom,Ha1a geom⟩,
     ⟨Ha0ge geom,HaM11 geom bad⟩⟩,
     ⟨⟨Ha0ge geom,Ha2a geom⟩,
     ⟨Ha0ge geom,Ha2pm geom⟩⟩⟩,
     ⟨⟨⟨Ha0ge geom,Ha3a geom⟩,
     ⟨Ha0hm geom,Ha0mr geom⟩⟩,
     ⟨⟨Ha0hm geom,Ha0md geom⟩,
     ⟨Ha0hm geom,HaM01 geom bad⟩⟩⟩⟩⟩
private theorem valid14 {x : Env} (geom : Feasible x) (bad : Bad x) : block14.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0hm geom,HaE01 geom bad⟩,
     ⟨Ha0hm geom,Ha1hm geom⟩⟩,
     ⟨⟨Ha0hm geom,HaE12 geom bad⟩,
     ⟨Ha0hm geom,Ha3h geom⟩⟩⟩,
     ⟨⟨⟨Ha0hr geom,Ha1h geom⟩,
     ⟨Ha0hd geom,HaM11 geom bad⟩⟩,
     ⟨⟨Ha0hd geom,Ha2h geom⟩,
     ⟨Ha0hd geom,Ha2pm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0hd geom,Ha2hm geom⟩,
     ⟨Ha0hd geom,Ha3h geom⟩⟩,
     ⟨⟨Ha0ml geom,Ha0md geom⟩,
     ⟨Ha0ml geom,Ha3h geom⟩⟩⟩,
     ⟨⟨⟨Ha0mr geom,Ha1h geom⟩,
     ⟨Ha0mr geom,Ha2g geom⟩⟩,
     ⟨⟨Ha0md geom,HaE02 geom bad⟩,
     ⟨Ha0md geom,Ha1a geom⟩⟩⟩⟩⟩
private theorem valid15 {x : Env} (geom : Feasible x) (bad : Bad x) : block15.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0md geom,Ha1pd geom⟩,
     ⟨Ha0md geom,Ha1gm geom⟩⟩,
     ⟨⟨Ha0md geom,Ha1me geom⟩,
     ⟨Ha0md geom,HaM11 geom bad⟩⟩⟩,
     ⟨⟨⟨Ha0md geom,Ha2a geom⟩,
     ⟨Ha0md geom,Ha2g geom⟩⟩,
     ⟨⟨Ha0md geom,Ha2h geom⟩,
     ⟨Ha0md geom,Ha2pm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0md geom,Ha2gm geom⟩,
     ⟨Ha0md geom,Ha2hm geom⟩⟩,
     ⟨⟨Ha0md geom,Ha3a geom⟩,
     ⟨Ha0md geom,Ha3g geom⟩⟩⟩,
     ⟨⟨⟨Ha0md geom,Ha3pm geom⟩,
     ⟨Ha0md geom,Ha3wm geom⟩⟩,
     ⟨⟨Ha0md geom,Ha3gm geom⟩,
     ⟨Ha0md geom,Ha3hm geom⟩⟩⟩⟩⟩
private theorem valid16 {x : Env} (geom : Feasible x) (bad : Bad x) : block16.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0me geom,Ha0me geom⟩,
     ⟨Ha0me geom,HaE01 geom bad⟩⟩,
     ⟨⟨Ha0me geom,Ha1a geom⟩,
     ⟨Ha0me geom,Ha1h geom⟩⟩⟩,
     ⟨⟨⟨Ha0me geom,Ha1pe geom⟩,
     ⟨Ha0me geom,Ha1gm geom⟩⟩,
     ⟨⟨Ha0me geom,Ha1me geom⟩,
     ⟨Ha0me geom,HaD12 geom bad⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha0me geom,Ha2a geom⟩,
     ⟨Ha0me geom,Ha2g geom⟩⟩,
     ⟨⟨Ha0me geom,Ha2h geom⟩,
     ⟨Ha0me geom,Ha2pm geom⟩⟩⟩,
     ⟨⟨⟨Ha0me geom,Ha2vl geom⟩,
     ⟨Ha0me geom,Ha2gm geom⟩⟩,
     ⟨⟨Ha0me geom,Ha2hm geom⟩,
     ⟨Ha0me geom,Ha3a geom⟩⟩⟩⟩⟩
private theorem valid17 {x : Env} (geom : Feasible x) (bad : Bad x) : block17.valid x := by
  exact ⟨⟨⟨⟨⟨Ha0me geom,Ha3g geom⟩,
     ⟨Ha0me geom,Ha3pm geom⟩⟩,
     ⟨⟨Ha0me geom,Ha3wm geom⟩,
     ⟨Ha0me geom,Ha3gm geom⟩⟩⟩,
     ⟨⟨⟨Ha0me geom,Ha3hm geom⟩,
     ⟨HaM00 geom bad,Ha3g geom⟩⟩,
     ⟨⟨HaM01 geom bad,HaE02 geom bad⟩,
     ⟨HaM01 geom bad,Ha1wd geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨HaM01 geom bad,Ha1md geom⟩,
     ⟨HaM01 geom bad,Ha2hm geom⟩⟩,
     ⟨⟨HaM01 geom bad,Ha3d geom⟩,
     ⟨HaM02 geom bad,Ha1a geom⟩⟩⟩,
     ⟨⟨⟨HaM02 geom bad,Ha1gm geom⟩,
     ⟨HaM02 geom bad,Ha1hm geom⟩⟩,
     ⟨⟨HaM02 geom bad,Ha1md geom⟩,
     ⟨HaM02 geom bad,HaD11 geom bad⟩⟩⟩⟩⟩
private theorem valid18 {x : Env} (geom : Feasible x) (bad : Bad x) : block18.valid x := by
  exact ⟨⟨⟨⟨⟨HaM02 geom bad,Ha2e geom⟩,
     ⟨HaM02 geom bad,Ha2h geom⟩⟩,
     ⟨⟨HaM02 geom bad,Ha3d geom⟩,
     ⟨HaM02 geom bad,Ha3wd geom⟩⟩⟩,
     ⟨⟨⟨HaM02 geom bad,Ha3gm geom⟩,
     ⟨HaM02 geom bad,Ha3gl geom⟩⟩,
     ⟨⟨HaD02 geom bad,HaM11 geom bad⟩,
     ⟨HaD02 geom bad,Ha2wm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨HaD02 geom bad,Ha3hm geom⟩,
     ⟨HaE01 geom bad,Ha1a geom⟩⟩,
     ⟨⟨HaE01 geom bad,Ha1h geom⟩,
     ⟨HaE01 geom bad,Ha1wd geom⟩⟩⟩,
     ⟨⟨⟨HaE01 geom bad,HaE10 geom bad⟩,
     ⟨HaE01 geom bad,Ha2a geom⟩⟩,
     ⟨⟨HaE01 geom bad,Ha2wd geom⟩,
     ⟨HaE01 geom bad,Ha2hm geom⟩⟩⟩⟩⟩
private theorem valid19 {x : Env} (geom : Feasible x) (bad : Bad x) : block19.valid x := by
  exact ⟨⟨⟨⟨⟨HaE01 geom bad,Ha3a geom⟩,
     ⟨HaE01 geom bad,Ha3pm geom⟩⟩,
     ⟨⟨HaE02 geom bad,Ha1a geom⟩,
     ⟨HaE02 geom bad,Ha1e geom⟩⟩⟩,
     ⟨⟨⟨HaE02 geom bad,Ha1g geom⟩,
     ⟨HaE02 geom bad,Ha1pe geom⟩⟩,
     ⟨⟨HaE02 geom bad,Ha1hm geom⟩,
     ⟨HaE02 geom bad,Ha1hr geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨HaE02 geom bad,Ha1hd geom⟩,
     ⟨HaE02 geom bad,Ha1mr geom⟩⟩,
     ⟨⟨HaE02 geom bad,Ha2a geom⟩,
     ⟨HaE02 geom bad,Ha2g geom⟩⟩⟩,
     ⟨⟨⟨HaE02 geom bad,Ha2h geom⟩,
     ⟨HaE02 geom bad,Ha2gm geom⟩⟩,
     ⟨⟨HaE02 geom bad,Ha3hm geom⟩,
     ⟨Ha1a geom,Ha1a geom⟩⟩⟩⟩⟩
private theorem valid20 {x : Env} (geom : Feasible x) (bad : Bad x) : block20.valid x := by
  exact ⟨⟨⟨⟨⟨Ha1a geom,Ha1h geom⟩,
     ⟨Ha1a geom,Ha1wm geom⟩⟩,
     ⟨⟨Ha1a geom,Ha1gm geom⟩,
     ⟨Ha1a geom,Ha1hm geom⟩⟩⟩,
     ⟨⟨⟨Ha1a geom,Ha1mr geom⟩,
     ⟨Ha1a geom,Ha1md geom⟩⟩,
     ⟨⟨Ha1a geom,HaM10 geom bad⟩,
     ⟨Ha1a geom,HaM11 geom bad⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha1a geom,HaD10 geom bad⟩,
     ⟨Ha1a geom,HaE11 geom bad⟩⟩,
     ⟨⟨Ha1a geom,HaE12 geom bad⟩,
     ⟨Ha1a geom,Ha2a geom⟩⟩⟩,
     ⟨⟨⟨Ha1a geom,Ha2h geom⟩,
     ⟨Ha1a geom,Ha2pd geom⟩⟩,
     ⟨⟨Ha1a geom,Ha2gm geom⟩,
     ⟨Ha1a geom,Ha3a geom⟩⟩⟩⟩⟩
private theorem valid21 {x : Env} (geom : Feasible x) (bad : Bad x) : block21.valid x := by
  exact ⟨⟨⟨⟨⟨Ha1a geom,Ha3d geom⟩,
     ⟨Ha1a geom,Ha3g geom⟩⟩,
     ⟨⟨Ha1a geom,Ha3h geom⟩,
     ⟨Ha1a geom,Ha3wd geom⟩⟩⟩,
     ⟨⟨⟨Ha1d geom,Ha1gm geom⟩,
     ⟨Ha1d geom,Ha1md geom⟩⟩,
     ⟨⟨Ha1d geom,Ha3a geom⟩,
     ⟨Ha1e geom,Ha1hm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha1e geom,HaD11 geom bad⟩,
     ⟨Ha1e geom,Ha2hm geom⟩⟩,
     ⟨⟨Ha1e geom,Ha3a geom⟩,
     ⟨Ha1w geom,Ha1md geom⟩⟩⟩,
     ⟨⟨⟨Ha1w geom,Ha3a geom⟩,
     ⟨Ha1w geom,Ha3h geom⟩⟩,
     ⟨⟨Ha1p geom,Ha2a geom⟩,
     ⟨Ha1p geom,Ha3a geom⟩⟩⟩⟩⟩
private theorem valid22 {x : Env} (geom : Feasible x) (bad : Bad x) : block22.valid x := by
  exact ⟨⟨⟨⟨⟨Ha1g geom,Ha1pd geom⟩,
     ⟨Ha1g geom,HaM11 geom bad⟩⟩,
     ⟨⟨Ha1g geom,HaD11 geom bad⟩,
     ⟨Ha1g geom,HaE12 geom bad⟩⟩⟩,
     ⟨⟨⟨Ha1g geom,Ha2d geom⟩,
     ⟨Ha1g geom,Ha2h geom⟩⟩,
     ⟨⟨Ha1g geom,Ha2pm geom⟩,
     ⟨Ha1g geom,Ha2vm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha1g geom,Ha2hm geom⟩,
     ⟨Ha1g geom,Ha3d geom⟩⟩,
     ⟨⟨Ha1g geom,Ha3e geom⟩,
     ⟨Ha1g geom,Ha3p geom⟩⟩⟩,
     ⟨⟨⟨Ha1g geom,Ha3g geom⟩,
     ⟨Ha1g geom,Ha3wm geom⟩⟩,
     ⟨⟨Ha1h geom,Ha1pe geom⟩,
     ⟨Ha1h geom,Ha1wr geom⟩⟩⟩⟩⟩
private theorem valid23 {x : Env} (geom : Feasible x) (bad : Bad x) : block23.valid x := by
  exact ⟨⟨⟨⟨⟨Ha1h geom,Ha1ge geom⟩,
     ⟨Ha1h geom,Ha1hd geom⟩⟩,
     ⟨⟨Ha1h geom,Ha1md geom⟩,
     ⟨Ha1h geom,Ha1me geom⟩⟩⟩,
     ⟨⟨⟨Ha1h geom,HaM11 geom bad⟩,
     ⟨Ha1h geom,HaD11 geom bad⟩⟩,
     ⟨⟨Ha1h geom,HaE11 geom bad⟩,
     ⟨Ha1h geom,Ha2a geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha1h geom,Ha2h geom⟩,
     ⟨Ha1h geom,Ha2hm geom⟩⟩,
     ⟨⟨Ha1h geom,Ha3a geom⟩,
     ⟨Ha1h geom,Ha3d geom⟩⟩⟩,
     ⟨⟨⟨Ha1h geom,Ha3h geom⟩,
     ⟨Ha1h geom,Ha3hm geom⟩⟩,
     ⟨⟨Ha1pm geom,Ha3a geom⟩,
     ⟨Ha1pe geom,HaD10 geom bad⟩⟩⟩⟩⟩
private theorem valid24 {x : Env} (geom : Feasible x) (bad : Bad x) : block24.valid x := by
  exact ⟨⟨⟨⟨⟨Ha1vm geom,Ha3hm geom⟩,
     ⟨Ha1ve geom,HaM11 geom bad⟩⟩,
     ⟨⟨Ha1ve geom,Ha2wm geom⟩,
     ⟨Ha1wm geom,Ha1gm geom⟩⟩⟩,
     ⟨⟨⟨Ha1wm geom,Ha1me geom⟩,
     ⟨Ha1wm geom,HaE11 geom bad⟩⟩,
     ⟨⟨Ha1wr geom,Ha2pm geom⟩,
     ⟨Ha1wr geom,Ha2hm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha1wr geom,Ha3wm geom⟩,
     ⟨Ha1wd geom,Ha1me geom⟩⟩,
     ⟨⟨Ha1wd geom,HaM11 geom bad⟩,
     ⟨Ha1gm geom,Ha1me geom⟩⟩⟩,
     ⟨⟨⟨Ha1gm geom,HaM10 geom bad⟩,
     ⟨Ha1gm geom,HaD10 geom bad⟩⟩,
     ⟨⟨Ha1gm geom,HaE11 geom bad⟩,
     ⟨Ha1gm geom,Ha2a geom⟩⟩⟩⟩⟩
private theorem valid25 {x : Env} (geom : Feasible x) (bad : Bad x) : block25.valid x := by
  exact ⟨⟨⟨⟨⟨Ha1gm geom,Ha2pd geom⟩,
     ⟨Ha1gm geom,Ha2pe geom⟩⟩,
     ⟨⟨Ha1gm geom,Ha2ve geom⟩,
     ⟨Ha1gm geom,Ha2hd geom⟩⟩⟩,
     ⟨⟨⟨Ha1gm geom,Ha2md geom⟩,
     ⟨Ha1gm geom,Ha2me geom⟩⟩,
     ⟨⟨Ha1gm geom,Ha3a geom⟩,
     ⟨Ha1gm geom,Ha3pm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha1gm geom,Ha3wd geom⟩,
     ⟨Ha1ge geom,Ha3g geom⟩⟩,
     ⟨⟨Ha1hm geom,Ha1mr geom⟩,
     ⟨Ha1hm geom,Ha1md geom⟩⟩⟩,
     ⟨⟨⟨Ha1hm geom,HaM10 geom bad⟩,
     ⟨Ha1hm geom,HaD10 geom bad⟩⟩,
     ⟨⟨Ha1hm geom,HaE10 geom bad⟩,
     ⟨Ha1hm geom,Ha2h geom⟩⟩⟩⟩⟩
private theorem valid26 {x : Env} (geom : Feasible x) (bad : Bad x) : block26.valid x := by
  exact ⟨⟨⟨⟨⟨Ha1hm geom,Ha3h geom⟩,
     ⟨Ha1hm geom,Ha3pm geom⟩⟩,
     ⟨⟨Ha1hm geom,Ha3hm geom⟩,
     ⟨Ha1hd geom,Ha3h geom⟩⟩⟩,
     ⟨⟨⟨Ha1mr geom,Ha2a geom⟩,
     ⟨Ha1mr geom,Ha2hm geom⟩⟩,
     ⟨⟨Ha1mr geom,Ha3a geom⟩,
     ⟨Ha1mr geom,Ha3g geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha1mr geom,Ha3wm geom⟩,
     ⟨Ha1md geom,HaD10 geom bad⟩⟩,
     ⟨⟨Ha1md geom,HaD11 geom bad⟩,
     ⟨Ha1md geom,HaE11 geom bad⟩⟩⟩,
     ⟨⟨⟨Ha1md geom,Ha2a geom⟩,
     ⟨Ha1md geom,Ha2g geom⟩⟩,
     ⟨⟨Ha1md geom,Ha2h geom⟩,
     ⟨Ha1md geom,Ha2wd geom⟩⟩⟩⟩⟩
private theorem valid27 {x : Env} (geom : Feasible x) (bad : Bad x) : block27.valid x := by
  exact ⟨⟨⟨⟨⟨Ha1md geom,Ha3pm geom⟩,
     ⟨Ha1md geom,Ha3pe geom⟩⟩,
     ⟨⟨Ha1md geom,Ha3wm geom⟩,
     ⟨Ha1me geom,HaD11 geom bad⟩⟩⟩,
     ⟨⟨⟨Ha1me geom,HaE10 geom bad⟩,
     ⟨Ha1me geom,Ha2g geom⟩⟩,
     ⟨⟨Ha1me geom,Ha2wd geom⟩,
     ⟨Ha1me geom,Ha3g geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨HaM10 geom bad,Ha2d geom⟩,
     ⟨HaM10 geom bad,Ha2e geom⟩⟩,
     ⟨⟨HaM10 geom bad,Ha2g geom⟩,
     ⟨HaM10 geom bad,Ha2h geom⟩⟩⟩,
     ⟨⟨⟨HaM10 geom bad,Ha3a geom⟩,
     ⟨HaM10 geom bad,Ha3gm geom⟩⟩,
     ⟨⟨HaM10 geom bad,Ha3hm geom⟩,
     ⟨HaM11 geom bad,HaD11 geom bad⟩⟩⟩⟩⟩
private theorem valid28 {x : Env} (geom : Feasible x) (bad : Bad x) : block28.valid x := by
  exact ⟨⟨⟨⟨⟨HaM11 geom bad,Ha2a geom⟩,
     ⟨HaM11 geom bad,Ha2pm geom⟩⟩,
     ⟨⟨HaM11 geom bad,Ha2gm geom⟩,
     ⟨HaM11 geom bad,Ha2hm geom⟩⟩⟩,
     ⟨⟨⟨HaM11 geom bad,Ha3d geom⟩,
     ⟨HaM11 geom bad,Ha3e geom⟩⟩,
     ⟨⟨HaM11 geom bad,Ha3vm geom⟩,
     ⟨HaM12 geom bad,HaE10 geom bad⟩⟩⟩⟩,
     ⟨⟨⟨⟨HaD10 geom bad,Ha2a geom⟩,
     ⟨HaD10 geom bad,Ha3hm geom⟩⟩,
     ⟨⟨HaD11 geom bad,HaE10 geom bad⟩,
     ⟨HaD11 geom bad,Ha2vm geom⟩⟩⟩,
     ⟨⟨⟨HaD11 geom bad,Ha2ve geom⟩,
     ⟨HaD11 geom bad,Ha2hm geom⟩⟩,
     ⟨⟨HaD11 geom bad,Ha3pm geom⟩,
     ⟨HaD11 geom bad,Ha3pd geom⟩⟩⟩⟩⟩
private theorem valid29 {x : Env} (geom : Feasible x) (bad : Bad x) : block29.valid x := by
  exact ⟨⟨⟨⟨⟨HaD11 geom bad,Ha3gm geom⟩,
     ⟨HaD12 geom bad,Ha2wm geom⟩⟩,
     ⟨⟨HaD12 geom bad,Ha2wd geom⟩,
     ⟨HaD12 geom bad,Ha3g geom⟩⟩⟩,
     ⟨⟨⟨HaD12 geom bad,Ha3h geom⟩,
     ⟨HaE10 geom bad,Ha2d geom⟩⟩,
     ⟨⟨HaE10 geom bad,Ha2g geom⟩,
     ⟨HaE10 geom bad,Ha2pm geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨HaE10 geom bad,Ha3a geom⟩,
     ⟨HaE10 geom bad,Ha3wd geom⟩⟩,
     ⟨⟨HaE10 geom bad,Ha3gm geom⟩,
     ⟨HaE10 geom bad,Ha3hm geom⟩⟩⟩,
     ⟨⟨⟨HaE11 geom bad,Ha2a geom⟩,
     ⟨HaE11 geom bad,Ha2h geom⟩⟩,
     ⟨⟨HaE11 geom bad,Ha2pd geom⟩,
     ⟨HaE11 geom bad,Ha2gm geom⟩⟩⟩⟩⟩
private theorem valid30 {x : Env} (geom : Feasible x) (bad : Bad x) : block30.valid x := by
  exact ⟨⟨⟨⟨⟨HaE11 geom bad,Ha2hm geom⟩,
     ⟨HaE12 geom bad,Ha2a geom⟩⟩,
     ⟨⟨HaE12 geom bad,Ha3g geom⟩,
     ⟨Ha2a geom,Ha2u geom⟩⟩⟩,
     ⟨⟨⟨Ha2a geom,Ha2d geom⟩,
     ⟨Ha2a geom,Ha2w geom⟩⟩,
     ⟨⟨Ha2a geom,Ha2p geom⟩,
     ⟨Ha2a geom,Ha2h geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha2a geom,Ha2ge geom⟩,
     ⟨Ha2a geom,Ha2md geom⟩⟩,
     ⟨⟨Ha2a geom,Ha2me geom⟩,
     ⟨Ha2a geom,Ha3d geom⟩⟩⟩,
     ⟨⟨⟨Ha2a geom,Ha3e geom⟩,
     ⟨Ha2a geom,Ha3w geom⟩⟩,
     ⟨⟨Ha2a geom,Ha3p geom⟩,
     ⟨Ha2a geom,Ha3g geom⟩⟩⟩⟩⟩
private theorem valid31 {x : Env} (geom : Feasible x) : block31.valid x := by
  exact ⟨⟨⟨⟨⟨Ha2a geom,Ha3h geom⟩,
     ⟨Ha2u geom,Ha3a geom⟩⟩,
     ⟨⟨Ha2d geom,Ha3a geom⟩,
     ⟨Ha2d geom,Ha3g geom⟩⟩⟩,
     ⟨⟨⟨Ha2d geom,Ha3h geom⟩,
     ⟨Ha2d geom,Ha3gm geom⟩⟩,
     ⟨⟨Ha2e geom,Ha2hm geom⟩,
     ⟨Ha2e geom,Ha3e geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha2e geom,Ha3p geom⟩,
     ⟨Ha2e geom,Ha3h geom⟩⟩,
     ⟨⟨Ha2r geom,Ha3a geom⟩,
     ⟨Ha2r geom,Ha3h geom⟩⟩⟩,
     ⟨⟨⟨Ha2w geom,Ha3a geom⟩,
     ⟨Ha2w geom,Ha3h geom⟩⟩,
     ⟨⟨Ha2p geom,Ha3a geom⟩,
     ⟨Ha2p geom,Ha3g geom⟩⟩⟩⟩⟩
private theorem valid32 {x : Env} (geom : Feasible x) : block32.valid x := by
  exact ⟨⟨⟨⟨⟨Ha2g geom,Ha2vl geom⟩,
     ⟨Ha2g geom,Ha2wm geom⟩⟩,
     ⟨⟨Ha2g geom,Ha3e geom⟩,
     ⟨Ha2g geom,Ha3g geom⟩⟩⟩,
     ⟨⟨⟨Ha2g geom,Ha3gm geom⟩,
     ⟨Ha2h geom,Ha2h geom⟩⟩,
     ⟨⟨Ha2h geom,Ha2wm geom⟩,
     ⟨Ha2h geom,Ha2wr geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha2h geom,Ha2wd geom⟩,
     ⟨Ha2h geom,Ha2hm geom⟩⟩,
     ⟨⟨Ha2h geom,Ha3a geom⟩,
     ⟨Ha2h geom,Ha3d geom⟩⟩⟩,
     ⟨⟨⟨Ha2h geom,Ha3e geom⟩,
     ⟨Ha2h geom,Ha3w geom⟩⟩,
     ⟨⟨Ha2h geom,Ha3hm geom⟩,
     ⟨Ha2pm geom,Ha3d geom⟩⟩⟩⟩⟩
private theorem valid33 {x : Env} (geom : Feasible x) : block33.valid x := by
  exact ⟨⟨⟨⟨⟨Ha2pm geom,Ha3h geom⟩,
     ⟨Ha2pm geom,Ha3hm geom⟩⟩,
     ⟨⟨Ha2pe geom,Ha3d geom⟩,
     ⟨Ha2vm geom,Ha2gm geom⟩⟩⟩,
     ⟨⟨⟨Ha2vm geom,Ha2mr geom⟩,
     ⟨Ha2vm geom,Ha2md geom⟩⟩,
     ⟨⟨Ha2vm geom,Ha3g geom⟩,
     ⟨Ha2wm geom,Ha2me geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha2wm geom,Ha3g geom⟩,
     ⟨Ha2wm geom,Ha3vm geom⟩⟩,
     ⟨⟨Ha2wm geom,Ha3gm geom⟩,
     ⟨Ha2gm geom,Ha3d geom⟩⟩⟩,
     ⟨⟨⟨Ha2gm geom,Ha3h geom⟩,
     ⟨Ha2gm geom,Ha3hm geom⟩⟩,
     ⟨⟨Ha2ge geom,Ha3a geom⟩,
     ⟨Ha2hm geom,Ha2md geom⟩⟩⟩⟩⟩
private theorem valid34 {x : Env} (geom : Feasible x) : block34.valid x := by
  exact ⟨⟨⟨⟨⟨Ha2hm geom,Ha3h geom⟩,
     ⟨Ha2hm geom,Ha3hm geom⟩⟩,
     ⟨⟨Ha2md geom,Ha3a geom⟩,
     ⟨Ha2me geom,Ha3a geom⟩⟩⟩,
     ⟨⟨⟨Ha3a geom,Ha3d geom⟩,
     ⟨Ha3a geom,Ha3e geom⟩⟩,
     ⟨⟨Ha3a geom,Ha3w geom⟩,
     ⟨Ha3a geom,Ha3p geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha3a geom,Ha3g geom⟩,
     ⟨Ha3a geom,Ha3h geom⟩⟩,
     ⟨⟨Ha3d geom,Ha3pm geom⟩,
     ⟨Ha3d geom,Ha3gm geom⟩⟩⟩,
     ⟨⟨⟨Ha3d geom,Ha3hm geom⟩,
     ⟨Ha3w geom,Ha3hm geom⟩⟩,
     ⟨⟨Ha3p geom,Ha3hm geom⟩,
     ⟨Ha3g geom,Ha3pm geom⟩⟩⟩⟩⟩
private theorem valid35 {x : Env} (geom : Feasible x) : block35.valid x := by
  exact ⟨⟨⟨⟨⟨Ha3g geom,Ha3hm geom⟩,
     ⟨Ha3h geom,Ha3pm geom⟩⟩,
     ⟨⟨Ha3h geom,Ha3pl geom⟩,
     ⟨Ha3h geom,Ha3pe geom⟩⟩⟩,
     ⟨⟨⟨Ha3h geom,Ha3wr geom⟩,
     ⟨Ha3h geom,Ha3wd geom⟩⟩,
     ⟨⟨Ha3h geom,Ha3gm geom⟩,
     ⟨Ha3h geom,Ha3gl geom⟩⟩⟩⟩,
     ⟨⟨⟨⟨Ha3h geom,Ha3hm geom⟩,
     ⟨Ha3pm geom,Ha3wm geom⟩⟩,
     ⟨⟨Ha3vm geom,Ha3hm geom⟩,
     ⟨Ha3gm geom,Ha3ml geom⟩⟩⟩,
     ⟨⟨⟨Ha3hm geom,Ha3hm geom⟩,
     ⟨Ha3hm geom,Ha3mr geom⟩⟩,
     ⟨Hq0hw geom,
     Hq0mw geom⟩⟩⟩⟩
private theorem valid36 {x : Env} (geom : Feasible x) (bad : Bad x) : block36.valid x := by
  exact ⟨⟨⟨⟨Hq0pgw geom,
     Hq0pmw geom⟩,
     ⟨Hq0vpw geom,
     Hq0vpg geom⟩⟩,
     ⟨⟨Hq0vmw geom,
     Hq0hpw geom⟩,
     ⟨Hq0hmw geom,
     Hq0mgw geom⟩⟩⟩,
     ⟨⟨⟨HqM0 geom bad,
     HqE0 geom bad⟩,
     ⟨Hq1hw geom,
     Hq1hg geom⟩⟩,
     ⟨⟨Hq1hm geom,
     Hq1pgw geom⟩,
     ⟨Hq1hpg geom,
     Hq1hgw geom⟩⟩⟩⟩
private theorem valid37 {x : Env} (geom : Feasible x) (bad : Bad x) : block37.valid x := by
  exact ⟨⟨⟨⟨Hq1hmw geom,
     Hq1hmg geom⟩,
     ⟨Hq1mpw geom,
     Hq1mpg geom⟩⟩,
     ⟨⟨HqM1 geom bad,
     HqD1 geom bad⟩,
     ⟨HqE1 geom bad,
     Hq2hw geom⟩⟩⟩,
     ⟨⟨⟨Hq2vpw geom,
     Hq2vpg geom⟩,
     ⟨Hq2vmw geom,
     Hq2hvg geom⟩⟩,
     ⟨⟨Hq2hvm geom,
     Hq2hwg geom⟩,
     ⟨Hq2hmw geom,
     Hq2mwg geom⟩⟩⟩⟩
private theorem valid38 {x : Env} (geom : Feasible x) : block38.valid x := by
  exact ⟨⟨⟨Hq3hw geom,
     ⟨Hq3hg geom,
     Hq3hpw geom⟩⟩,
     ⟨Hq3hpg geom,
     ⟨Hq3hmg geom,
     True.intro⟩⟩⟩,
     ⟨⟨True.intro,
     ⟨True.intro,
     True.intro⟩⟩,
     ⟨⟨True.intro,
     True.intro⟩,
     ⟨True.intro,
     True.intro⟩⟩⟩⟩

theorem valid_of_geometry {x : Env} (geom : Feasible x) (budgetH : total x ≤ 43/25)
    (bad : Bad x) : proofData.valid x := by
  exact ⟨⟨⟨⟨⟨valid0 geom budgetH,
     valid1 geom budgetH bad⟩,
     ⟨valid2 geom budgetH bad,
     valid3 geom bad⟩⟩,
     ⟨⟨valid4 geom bad,
     valid5 geom bad⟩,
     ⟨valid6 geom bad,
     ⟨valid7 geom bad,
     valid8 geom bad⟩⟩⟩⟩,
     ⟨⟨⟨valid9 geom bad,
     valid10 geom bad⟩,
     ⟨valid11 geom bad,
     ⟨valid12 geom bad,
     valid13 geom bad⟩⟩⟩,
     ⟨⟨valid14 geom bad,
     valid15 geom bad⟩,
     ⟨valid16 geom bad,
     ⟨valid17 geom bad,
     valid18 geom bad⟩⟩⟩⟩⟩,
     ⟨⟨⟨⟨valid19 geom bad,
     valid20 geom bad⟩,
     ⟨valid21 geom bad,
     ⟨valid22 geom bad,
     valid23 geom bad⟩⟩⟩,
     ⟨⟨valid24 geom bad,
     valid25 geom bad⟩,
     ⟨valid26 geom bad,
     ⟨valid27 geom bad,
     valid28 geom bad⟩⟩⟩⟩,
     ⟨⟨⟨valid29 geom bad,
     valid30 geom bad⟩,
     ⟨valid31 geom,
     ⟨valid32 geom,
     valid33 geom⟩⟩⟩,
     ⟨⟨valid34 geom,
     valid35 geom⟩,
     ⟨valid36 geom bad,
     ⟨valid37 geom bad,
     valid38 geom⟩⟩⟩⟩⟩⟩

theorem six_small {x : Env} (geom : Feasible x) (hu : total x ≤ 43/25) :
    ∃ r i, i < 2 ∧ trap x r i < 97999/100000 := by
  by_contra! bad
  exact no_bad_data x geom.one geom.box (valid_of_geometry geom hu bad)

theorem scalar_M3 {x : Env} (geom : Feasible x) {a b k : ℝ}
    (ha : 1/14 < a) (hb : 1/14 < b) (hk : 7/10 ≤ k) (hup : k ≤ 5/7)
    (hF : 2*((1-2*a)+(1-2*b))-(1-2*a)*(1-2*b) ≤ total x)
    (hu : total x ≤ 8*(k+(1-7/5*k)*(1-(a+b)/2)-1/2)) :
    ∃ r i, i < 2 ∧ trap x r i + 1/100000 < 7/5*k := by
  obtain ⟨r,i,hi,hlt⟩ := six_small geom (budget ha hb hk hup hF hu)
  exact ⟨r,i,hi,by linarith⟩

/-- Final scalar implication. The geometric construction supplies the hypotheses.
    The six directions are evaluated after sorting the cap data. -/
theorem scalar_finish {x : Env} (geom : Feasible x) {a b k Tx Ty Q : ℝ}
    (hk : 0 < k) (ha : a ≤ 1/2) (hb : b ≤ 1/2)
    (hhexX : 1/4+(1-a)*Tx/2 ≤ k) (hhexY : 1/4+(1-b)*Ty/2 ≤ k)
    (hQ : Q ≤ 2*k^2)
    (hF : 2*((1-2*a)+(1-2*b))-(1-2*a)*(1-2*b) ≤ total x)
    (hu : 1/2 + total x/8 ≤ k + (1-a)*(1-Tx)/2 + (1-b)*(1-Ty)/2) :
    1 ≤ 7/5*k ∨ Tx ≤ 7/5*k ∨ Ty ≤ 7/5*k ∨ Q ≤ 7/5*k ∨
      ∃ r i, i < 2 ∧ trap x r i ≤ 7/5*k := by
  by_cases h1 : 1 ≤ 7/5*k
  · exact Or.inl h1
  right
  by_cases hx : Tx ≤ 7/5*k
  · exact Or.inl hx
  right
  by_cases hy : Ty ≤ 7/5*k
  · exact Or.inl hy
  right
  by_cases hq : Q ≤ 7/5*k
  · exact Or.inl hq
  right
  obtain ⟨hlo,hhi⟩ := bad_regime_interval hk (lt_of_not_ge h1) (lt_of_not_ge hq) hQ
  have ab := frame_height_bound hk ha hhexX (lt_of_not_ge hx) hhi
  have bb := frame_height_bound hk hb hhexY (lt_of_not_ge hy) hhi
  have ref := refined_total (by linarith : a < 1) (by linarith : b < 1)
    (lt_of_not_ge hx) (lt_of_not_ge hy)
  obtain ⟨r,i,hi,ht⟩ := scalar_M3 geom ab bb hlo.le hhi.le hF (by linarith)
  exact ⟨r,i,hi,by linarith⟩

end KuperbergQuadrilateral.Cert.Data
