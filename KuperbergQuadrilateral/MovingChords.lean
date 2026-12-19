module

public import KuperbergQuadrilateral.CapSupports
public import KuperbergQuadrilateral.Certificate

@[expose] public section

/-!
# Moving middle chords in the six directions

The lower and upper levels of the strip are read from opposite support
depths. Its middle line meets two edges of the midpoint diamond. Comparing
the chord endpoints with these intersections puts them in the two remaining
caps and gives their exact tangential coordinates.
-/

open Set MeasureTheory
noncomputable section
namespace KuperbergQuadrilateral

variable {K : Set Plane} {r s : ℝ}

def lowLevel (K : Set Plane) (r s : ℝ) := (1-depth K r s)/2
def highLevel (K : Set Plane) (r s : ℝ) := r+s - (1-depth (opposite '' K) r s)/2
def midLevel (K : Set Plane) (r s : ℝ) := (lowLevel K r s + highLevel K r s)/2

theorem Normal.chart_x (n : Normal r s) (p : Plane) : chart r s p 0 = p 0 := by
  have hs : s ≠ 0 := by linarith [n.y]
  simp [chart,hs]

theorem MidBody.level_strip (h : MidBody K) (n : Normal r s) :
    Strip (chart r s '' K) (lowLevel K r s) (highLevel K r s) := by
  have hu := h.depth_bounds n
  have hv := h.reflectXY.depth_bounds n
  refine ⟨h.toBody.image _,?_,?_,?_,?_⟩
  · unfold lowLevel highLevel
    linarith [n.x,n.y]
  · obtain ⟨p,hp,he⟩ := h.max_point n
    refine ⟨_, mem_image_of_mem _ (mem_cap.mp hp).1,?_⟩
    rw [chart_level,lowLevel,he,score]
    ring
  · obtain ⟨_,hp,he⟩ := h.reflectXY.max_point n
    obtain ⟨p,hp',rfl⟩ := (mem_cap.mp hp).1
    refine ⟨_,mem_image_of_mem _ hp',?_⟩
    rw [chart_level,highLevel,he,score,opposite_apply]
    simp only [level,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  · rintro _ ⟨p,hp,rfl⟩
    have h₀ := h.le_depth n hp
    have h₂ := h.reflectXY.le_depth n (mem_image_of_mem opposite hp)
    rw [opposite_apply] at h₂
    rw [chart_level,lowLevel,highLevel]
    simp only [score,level,Matrix.cons_val_zero,Matrix.cons_val_one] at h₀ h₂ ⊢
    constructor <;> linarith

theorem MidBody.middle_bounds (h : MidBody K) (n : Normal r s) :
    r/2 ≤ midLevel K r s ∧ midLevel K r s ≤ r+s/2 ∧
    s/2 ≤ midLevel K r s ∧ midLevel K r s ≤ r/2+s := by
  have hu := h.depth_bounds n
  have hv := h.reflectXY.depth_bounds n
  unfold midLevel lowLevel highLevel
  constructor
  · linarith [n.y]
  exact ⟨by linarith [n.x],by linarith [n.x],by linarith [n.y]⟩

theorem slice_segment {p q : Plane} {m a b c : ℝ} (h : Convex ℝ K)
    (hp : p ∈ K) (hq : q ∈ K) (hp' : p 1 ≤ m) (hq' : m ≤ q 1)
    (he : level a b p = c) (he' : level a b q = c) :
    ∃ z ∈ K, z 1 = m ∧ level a b z = c := by
  obtain ⟨u,v,hu,hv,hs,hz⟩ := exists_blend hp' hq'
  refine ⟨_,h hp hq hu hv hs,hz,?_⟩
  simp only [level,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he he' ⊢
  linear_combination u * he + v * he' + c * hs

/-- Bounds from the line segments MB--MR and ML--MT. -/
theorem MidBody.chord_crossings {l u : ℝ} (h : MidBody K) (n : Normal r s)
    (hc : Chord (chart r s '' K) (lowLevel K r s) (highLevel K r s) l u) :
    2*midLevel K r s+s ≤ 2*(r+s)*u ∧ 2*(r+s)*l ≤ 2*midLevel K r s-s := by
  obtain ⟨hl,hr,hl',hr'⟩ := h.middle_bounds n
  have ht : 0 ≤ 2*(r+s) := by linarith [n.x,n.y]
  constructor
  · obtain ⟨z,hz,he,hw⟩ := slice_segment (a := 2*(r+s)) (b := -2) (c := s)
      (m := midLevel K r s) hc.cv (mem_image_of_mem _ h.bottom) (mem_image_of_mem _ h.right)
      (by rw [chart_level]; simp only [level,MB,Matrix.cons_val_zero,Matrix.cons_val_one]; linarith)
      (by rw [chart_level]; simp only [level,MR,Matrix.cons_val_zero,Matrix.cons_val_one]; linarith)
      (by rw [level,n.chart_x,chart_level]; simp [MB,level]; ring)
      (by rw [level,n.chart_x,chart_level]; simp [MR,level]; ring)
    rw [level, he] at hw
    linarith only [hw,mul_le_mul_of_nonneg_left (hc.ends z hz he).2 ht]
  · obtain ⟨z,hz,he,hw⟩ := slice_segment (a := 2*(r+s)) (b := -2) (c := -s)
      (m := midLevel K r s) hc.cv (mem_image_of_mem _ h.left) (mem_image_of_mem _ h.top)
      (by rw [chart_level]; simp only [level,ML,Matrix.cons_val_zero,Matrix.cons_val_one]; linarith)
      (by rw [chart_level]; simp only [level,MT,Matrix.cons_val_zero,Matrix.cons_val_one]; linarith)
      (by rw [level,n.chart_x,chart_level]; simp [ML,level]; ring)
      (by rw [level,n.chart_x,chart_level]; simp [MT,level]; ring)
    rw [level, he] at hw
    linarith only [hw,mul_le_mul_of_nonneg_left (hc.ends z hz he).1 ht]

def aligned (r s a b : ℝ) (P : Plane) : Prop :=
  (r+s)*tCoord P = (r-s)*(1+zCoord P)+a-b

def movingArea (r s a b u v : ℝ) :=
  (2*(r+s-1)+a+b)*(2+u+v)/(4*(r+s))

theorem MidBody.one_direction (h : MidBody K) (n : Normal r s) :
    ∃ P ∈ cap (flipX '' K), ∃ Q ∈ cap (flipY '' K),
      aligned r s (depth K r s) (depth (opposite '' K) r s) P ∧
      aligned r s (depth (opposite '' K) r s) (depth K r s) Q ∧
      Enclosed K (movingArea r s (depth K r s) (depth (opposite '' K) r s)
        (zCoord P) (zCoord Q)) := by
  obtain ⟨l,u,hc⟩ := (h.level_strip n).chord
  obtain ⟨hr,hl⟩ := h.chord_crossings n hc
  obtain ⟨p,hp,ep⟩ := hc.right
  obtain ⟨q,hq,eq⟩ := hc.left
  have px : p 0 = u := (n.chart_x p).symm.trans (congrFun ep 0)
  have qx : q 0 = l := (n.chart_x q).symm.trans (congrFun eq 0)
  have py : level r s p = midLevel K r s := (chart_level _ _ _).symm.trans (congrFun ep 1)
  have qy : level r s q = midLevel K r s := (chart_level _ _ _).symm.trans (congrFun eq 1)
  have hs : 0 < s := by linarith [n.y]
  have hrs : 0 < r+s := by linarith [n.x,n.y]
  subst l u
  unfold level at py qy
  refine ⟨flipX p,mem_cap.mpr ⟨mem_image_of_mem _ hp,?_⟩,flipY q,
    mem_cap.mpr ⟨mem_image_of_mem _ hq,?_⟩,?_,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ hs
    simp only [zCoord,flipX_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    linarith only [hr,py]
  · apply nonneg_of_mul_nonneg_right _ hs
    simp only [zCoord,flipY_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    linarith only [hl,qy]
  · unfold midLevel lowLevel highLevel at py
    simp only [aligned,tCoord,zCoord,flipX_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    linarith only [py]
  · unfold midLevel lowLevel highLevel at qy
    simp only [aligned,tCoord,zCoord,flipY_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    linarith only [qy]
  · have ht := hc.enclose.pull (chart_det (Or.inr hs.ne'))
    have hd : |(chart r s).linear.det| = s := by
      simp [chart,hs.ne',abs_of_pos hs]
    rw [hd] at ht
    have hw : 2*(r+s)*(p 0-q 0) = s*(2+zCoord (flipX p)+zCoord (flipY q)) := by
      simp only [zCoord,flipX_apply,flipY_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
      linarith only [py,qy]
    have hw' := (eq_div_iff (show 2*(r+s) ≠ 0 by positivity)).mpr
      ((mul_comm _ _).trans hw)
    rw [hw'] at ht
    convert ht using 1
    unfold movingArea lowLevel highLevel
    field_simp
    ring

/-- Contacts for one pair of reflected normals. Each cap supplies an endpoint
of precisely one of their two middle chords. -/
structure Moving (K : Set Plane) (r s : ℝ) (F : ℕ → Plane) : Prop where
  mem : ∀ i, i < 4 → F i ∈ cap (corner K i)
  align : ∀ i, i < 4 → aligned r s (depth (corner K (Cert.X i)) r s)
    (depth (corner K (Cert.Y i)) r s) (F i)
  enclose : ∀ i, i < 2 → Enclosed K
    (movingArea r s (depth (corner K i) r s) (depth (corner K (i+2)) r s)
      (zCoord (F (Cert.X i))) (zCoord (F (Cert.Y i))))

theorem MidBody.moving (h : MidBody K) (n : Normal r s) : ∃ F, Moving K r s F := by
  obtain ⟨P₁,h₁,P₃,h₃,e₁,e₃,t₀⟩ := h.one_direction n
  obtain ⟨P₀,h₀,P₂,h₂,e₀,e₂,t₁⟩ := h.reflectX.one_direction n
  rw [image_XX] at h₀
  rw [image_YX] at h₂
  rw [image_OX] at e₀ e₂ t₁
  let F := fun i : ℕ ↦ match i with
    | 0 => P₀
    | 1 => P₁
    | 2 => P₂
    | _ => P₃
  refine ⟨F,?_,?_,?_⟩
  · intro i hi
    obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · intro i hi
    obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    · exact e₀
    · exact e₁
    · exact e₂
    · exact e₃
  · intro i hi
    obtain rfl|rfl : i=0 ∨ i=1 := by omega
    · exact t₀
    · exact t₁.pull_unit (by simp)

end KuperbergQuadrilateral
