module

public import KuperbergQuadrilateral.CapSigns
public import KuperbergQuadrilateral.MovingChords

@[expose] public section

/-!
# Realizing the scalar certificate on the midpoint hull

A collection of contacts supplies every coordinate in the certificate. All
support and endpoint choices are made before combining the inequalities.
The four corners are ordered only after proving the area budget.
-/

open Set MeasureTheory
noncomputable section
namespace KuperbergQuadrilateral

variable {K : Set Plane} {a b : ℝ}

structure Contacts (K : Set Plane) where
  sorted : Sorted K
  P : ℕ → Plane
  V : ℕ → Plane
  W : ℕ → Plane
  M : ℕ → Plane
  G : ℕ → Plane
  H : ℕ → Plane
  diag : Moving K 1 1 P
  steep : Moving K 1 2 V
  shallow : Moving K 2 1 W
  maxM : ∀ i, M i ∈ cap (corner K i) ∧ depth (corner K i) 1 1 = score 1 1 (M i)
  maxG : ∀ i, G i ∈ cap (corner K i) ∧ depth (corner K i) 1 2 = score 1 2 (G i)
  maxH : ∀ i, H i ∈ cap (corner K i) ∧ depth (corner K i) 2 1 = score 2 1 (H i)

theorem Sorted.contacts (h : Sorted K) : Nonempty (Contacts K) := by
  obtain ⟨P,hp⟩ := h.toMidBody.moving normalM
  obtain ⟨V,hv⟩ := h.toMidBody.moving normalD
  obtain ⟨W,hw⟩ := h.toMidBody.moving normalE
  choose M hM using fun i ↦ (h.toMidBody.corner_body i).max_point normalM
  choose G hG using fun i ↦ (h.toMidBody.corner_body i).max_point normalD
  choose H hH using fun i ↦ (h.toMidBody.corner_body i).max_point normalE
  exact ⟨⟨h,P,V,W,M,G,H,hp,hv,hw,hM,hG,hH⟩⟩

namespace Contacts

variable (D : Contacts K)

def point (D : Contacts K) (i : ℕ) : Cert.Tag → Plane
  | .P => D.P i
  | .V => D.V i
  | .W => D.W i
  | .G => D.G i
  | .H => D.H i
  | .M => D.M i

theorem point_mem (i : ℕ) (hi : i < 4) (j : Cert.Tag) :
    D.point i j ∈ cap (corner K i) := by
  cases j
  · exact D.diag.mem i hi
  · exact D.steep.mem i hi
  · exact D.shallow.mem i hi
  · exact (D.maxG i).1
  · exact (D.maxH i).1
  · exact (D.maxM i).1

/-- The ten four-coordinate blocks, in the order of the integer replay. -/
def slot (D : Contacts K) (i : ℕ) : ℕ → ℝ
  | 0 => capArea (corner K i)
  | 1 => depth (corner K i) 1 1
  | 2 => zCoord (D.P i)
  | 3 => depth (corner K i) 1 2
  | 4 => depth (corner K i) 2 1
  | 5 => zCoord (D.V i)
  | 6 => zCoord (D.W i)
  | 7 => zCoord (D.G i)
  | 8 => zCoord (D.H i)
  | 9 => (1+tCoord (D.M i))/2
  | _ => 0

def env (D : Contacts K) : Cert.Env
  | 0 => 1
  | k+1 => D.slot (k%4) (k/4)

theorem read {i : ℕ} (hi : i < 4) (k : ℕ) : D.env (1+k*4+i) = D.slot i k := by
  rw [show 1+k*4+i = k*4+i+1 by omega, env,
    show (k*4+i)%4 = i by omega, show (k*4+i)/4 = k by omega]

theorem u_eq {i : ℕ} (hi : i < 4) : Cert.u D.env i = capArea (corner K i) := D.read hi 0
theorem m_eq {i : ℕ} (hi : i < 4) : Cert.m D.env i = depth (corner K i) 1 1 := D.read hi 1
theorem p_eq {i : ℕ} (hi : i < 4) : Cert.p D.env i = zCoord (D.P i) := D.read hi 2
theorem d_eq {i : ℕ} (hi : i < 4) : Cert.d D.env i = depth (corner K i) 1 2 := D.read hi 3
theorem e_eq {i : ℕ} (hi : i < 4) : Cert.e D.env i = depth (corner K i) 2 1 := D.read hi 4
theorem v_eq {i : ℕ} (hi : i < 4) : Cert.v D.env i = zCoord (D.V i) := D.read hi 5
theorem w_eq {i : ℕ} (hi : i < 4) : Cert.w D.env i = zCoord (D.W i) := D.read hi 6
theorem g_eq {i : ℕ} (hi : i < 4) : Cert.g D.env i = zCoord (D.G i) := D.read hi 7
theorem h_eq {i : ℕ} (hi : i < 4) : Cert.h D.env i = zCoord (D.H i) := D.read hi 8
theorem J_eq {i : ℕ} (hi : i < 4) : Cert.J D.env i = (1+tCoord (D.M i))/2 := D.read hi 9

theorem total_eq : Cert.total D.env = capTotal K := by
  rw [Cert.total,D.u_eq (by decide : 0 < 4),D.u_eq (by decide : 1 < 4),
    D.u_eq (by decide : 2 < 4),D.u_eq (by decide : 3 < 4)]
  rfl

theorem slot_bounds {i : ℕ} (hi : i < 4) (k : ℕ) : 0 ≤ D.slot i k ∧ D.slot i k ≤ 1 := by
  have h := D.sorted.toMidBody.corner_body i
  have hz (j : Cert.Tag) : 0 ≤ zCoord (D.point i j) ∧ zCoord (D.point i j) ≤ 1 := by
    obtain ⟨h₁,h₂,_⟩ := h.cap_bounds (D.point_mem i hi j)
    exact ⟨h₁,h₂⟩
  match k with
  | 0 => exact ⟨capArea_nonneg _,h.capArea_le⟩
  | 1 => exact h.depth_bounds normalM
  | 2 => exact hz .P
  | 3 => exact h.depth_bounds normalD
  | 4 => exact h.depth_bounds normalE
  | 5 => exact hz .V
  | 6 => exact hz .W
  | 7 => exact hz .G
  | 8 => exact hz .H
  | 9 =>
    obtain ⟨h₁,_,h₂,h₃⟩ := h.cap_bounds (D.maxM i).1
    rw [slot]
    constructor <;> linarith
  | _+10 => exact ⟨le_rfl,zero_le_one⟩

theorem env_bounds (i : ℕ) : 0 ≤ D.env i ∧ D.env i ≤ 1 := by
  cases i with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ j => exact D.slot_bounds (Nat.mod_lt j (by decide : 0 < 4)) (j/4)

theorem adjacent {i : ℕ} (hi : i < 4) : Cert.X i < 4 ∧ Cert.Y i < 4 := by
  obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  all_goals decide

/-- The tangential position in every row follows from a middle level or
an attained support. No numerical approximations enter these equalities. -/
theorem point_eq {i : ℕ} (hi : i < 4) (j : Cert.Tag) :
    Cert.pt D.env i j = encoded (D.point i j) := by
  obtain ⟨hx,hy⟩ := adjacent hi
  cases j
  · have he := D.diag.align i hi
    rw [Cert.pt,point,encoded,D.p_eq hi,D.m_eq hx,D.m_eq hy]
    unfold aligned at he
    congr 1
    linarith only [he]
  · have he := D.steep.align i hi
    rw [Cert.pt,point,encoded,D.v_eq hi,D.d_eq hx,D.d_eq hy]
    unfold aligned at he
    congr 1
    linarith only [he]
  · have he := D.shallow.align i hi
    rw [Cert.pt,point,encoded,D.w_eq hi,D.e_eq hx,D.e_eq hy]
    unfold aligned at he
    congr 1
    linarith only [he]
  · rw [Cert.pt,point,encoded,D.g_eq hi,D.d_eq hi,(D.maxG i).2]
    congr 1
    unfold score level tCoord zCoord
    ring
  · rw [Cert.pt,point,encoded,D.h_eq hi,D.e_eq hi,(D.maxH i).2]
    congr 1
    unfold score level tCoord zCoord
    ring
  · rw [Cert.pt,point,encoded,D.J_eq hi,D.m_eq hi,(D.maxM i).2,score_one]
    congr 1
    ring

theorem feasible : Cert.Feasible D.env where
  one := rfl
  box := D.env_bounds
  ord01 := by
    rw [D.m_eq (by decide : 1 < 4),D.m_eq (by decide : 0 < 4)]
    exact D.sorted.ord01
  ord02 := by
    rw [D.m_eq (by decide : 2 < 4),D.m_eq (by decide : 0 < 4)]
    exact D.sorted.ord02
  ord13 := by
    rw [D.m_eq (by decide : 3 < 4),D.m_eq (by decide : 1 < 4)]
    exact D.sorted.ord13
  area := by
    intro i hi
    rw [D.m_eq hi,D.u_eq hi]
    exact (D.sorted.toMidBody.corner_body i).diagonal_le
  gp := by
    intro i hi
    rw [D.d_eq hi,D.g_eq hi,(D.maxG i).2]
    exact normalD.score_le ((D.sorted.toMidBody.corner_body i).box (mem_cap.mp (D.maxG i).1).1)
  hp := by
    intro i hi
    rw [D.e_eq hi,D.h_eq hi,(D.maxH i).2]
    exact normalE.score_le ((D.sorted.toMidBody.corner_body i).box (mem_cap.mp (D.maxH i).1).1)
  below := by
    intro i hi j
    rw [D.point_eq hi j,D.m_eq hi,encoded]
    have he := (D.sorted.toMidBody.corner_body i).le_depth normalM
      (mem_cap.mp (D.point_mem i hi j)).1
    rw [score_one] at he
    exact he
  left := by
    intro i hi j
    rw [D.point_eq hi j,encoded]
    have ht := ((D.sorted.toMidBody.corner_body i).cap_bounds (D.point_mem i hi j)).2.2.1
    linarith only [ht]
  right := by
    intro i hi j
    rw [D.point_eq hi j,encoded]
    have ht := ((D.sorted.toMidBody.corner_body i).cap_bounds (D.point_mem i hi j)).2.2.2
    linarith only [ht]
  ds := by
    intro i hi j
    rw [D.point_eq hi j,D.d_eq hi,encoded]
    have he := (D.sorted.toMidBody.corner_body i).le_depth normalD
      (mem_cap.mp (D.point_mem i hi j)).1
    simp only [score,level,tCoord,zCoord] at he ⊢
    linarith only [he]
  es := by
    intro i hi j
    rw [D.point_eq hi j,D.e_eq hi,encoded]
    have he := (D.sorted.toMidBody.corner_body i).le_depth normalE
      (mem_cap.mp (D.point_mem i hi j)).1
    simp only [score,level,tCoord,zCoord] at he ⊢
    linarith only [he]
  pair := by
    intro i hi j k _
    rw [D.u_eq hi,D.point_eq hi j,D.point_eq hi k]
    exact (D.sorted.toMidBody.corner_body i).pair_row (D.point_mem i hi j) (D.point_mem i hi k)
  triple := by
    intro i hi j k l _
    simp only [D.u_eq hi,D.point_eq hi]
    exact (D.sorted.toMidBody.corner_body i).triple_row
      (D.point_mem i hi j) (D.point_mem i hi k) (D.point_mem i hi l)

theorem enclose (r : Cert.Dir) (i : ℕ) (hi : i < 2) : Enclosed K (Cert.trap D.env r i) := by
  have hi' : i < 4 := by omega
  have hj : i+2 < 4 := by omega
  obtain ⟨hx,hy⟩ := adjacent hi'
  cases r
  · have he := D.diag.enclose i hi
    norm_num [Cert.trap,Cert.height,Cert.width,Cert.base,Cert.scale,Cert.supZ,Cert.endZ,
      D.m_eq hi',D.m_eq hj,D.p_eq hx,D.p_eq hy,movingArea] at he ⊢
    exact he
  · have he := D.steep.enclose i hi
    norm_num [Cert.trap,Cert.height,Cert.width,Cert.base,Cert.scale,Cert.supZ,Cert.endZ,
      D.d_eq hi',D.d_eq hj,D.v_eq hx,D.v_eq hy,movingArea] at he ⊢
    exact he
  · have he := D.shallow.enclose i hi
    norm_num [Cert.trap,Cert.height,Cert.width,Cert.base,Cert.scale,Cert.supZ,Cert.endZ,
      D.e_eq hi',D.e_eq hj,D.w_eq hx,D.w_eq hy,movingArea] at he ⊢
    exact he

end Contacts

/-- Regardless of the original frame, this area budget suffices for one
of the six middle-chord trapezoids in the sorted coordinates. -/
theorem MidBody.six_small (h : MidBody K) (hk : area K ≤ 143/200) :
    ∃ t, Enclosed K t ∧ t < 97999/100000 := by
  obtain ⟨S,hs,ha,pull⟩ := h.sort
  obtain ⟨D⟩ := hs.contacts
  have hu : Cert.total D.env ≤ 43/25 := by
    rw [D.total_eq,hs.toMidBody.total_eq,ha]
    linarith
  obtain ⟨r,i,hi,ht⟩ := Cert.Data.six_small D.feasible hu
  exact ⟨_,pull _ (D.enclose r i hi),ht⟩

theorem Frame.heights (h : Frame K a b) (ha : a ≤ 1/2) (hb : b ≤ 1/2)
    (hbox : 7/5*area K < 1) (hx : 7/5*area K < T_x K) (hy : 7/5*area K < T_y K) :
    1/14 < a ∧ 1/14 < b := by
  have hk : 0 < area K := by linarith [h.area_half]
  have hu : area K < 5/7 := by linarith
  exact ⟨Cert.frame_height_bound hk ha (hexagon_bound h ha) hx hu,
    Cert.frame_height_bound hk hb (hexagon_bound_y h hb) hy hu⟩

/-- Two consecutive improvements to the midpoint area budget. -/
structure Budget (K : Set Plane) (a b : ℝ) : Prop where
  coarse : capTotal (midpointHull K) < 306/175
  sum : 1/2 < a+b
  total : capTotal (midpointHull K) < 43/25
  hull : area (midpointHull K) < 143/200

theorem Frame.budget (h : Frame K a b) (ha : a ≤ 1/2) (hb : b ≤ 1/2)
    (hbox : 7/5*area K < 1) (hx : 7/5*area K < T_x K) (hy : 7/5*area K < T_y K)
    (hk : 7/10 < area K) : Budget K a b := by
  obtain ⟨ha',hb'⟩ := h.heights ha hb hbox hx hy
  have href := Cert.refined_total (by linarith : a < 1) (by linarith : b < 1) hx hy
  have hu : capTotal (midpointHull K) < 8*(area K+(1-7/5*area K)*(1-(a+b)/2)-1/2) := by
    linarith only [href,h.midpoint_area ha hb,h.midBody.total_eq]
  have hp : 0 < 1-7/5*area K := sub_pos.mpr hbox
  have hc : capTotal (midpointHull K) < 306/175 := by
    linarith only [hk,hu,mul_pos hp (show 0 < (a+b)/2-1/14 by linarith)]
  have hs := Cert.forced_sum h.a_bounds.1 h.b_bounds.1 (h.forced ha hb) (by linarith)
  have ht : capTotal (midpointHull K) < 43/25 := by
    linarith only [hk,hu,mul_pos hp (show 0 < (a+b)/2-1/4 by linarith)]
  exact ⟨hc,hs,ht,by linarith only [ht,h.midBody.total_eq]⟩

end KuperbergQuadrilateral
