module

public import KuperbergQuadrilateral.MidpointGrowth

@[expose] public section

/-!
# The four caps

A cap is the part of a body between a corner of the square and the adjacent
edge of the midpoint diamond. We measure every cap in units of one eighth
of the original square.
-/

open Set MeasureTheory
noncomputable section
namespace KuperbergQuadrilateral

variable {K : Set Plane} {a b : ℝ} {p : Plane}

def zCoord (p : Plane) := 1-2*p 0-2*p 1
def tCoord (p : Plane) := 2*p 0-2*p 1

def cap (K : Set Plane) := below K 2 2 1
def capArea (K : Set Plane) := 8 * area (cap K)
def capTotal (K : Set Plane) :=
  capArea K + capArea (flipX '' K) + capArea (opposite '' K) + capArea (flipY '' K)

theorem mem_cap : p ∈ cap K ↔ p ∈ K ∧ 0 ≤ zCoord p := by
  simp only [cap,below,mem_inter_iff,mem_ofPred_eq,level,zCoord]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

theorem MidBody.cap_body (h : MidBody K) : Body (cap K) := h.toBody.cutLow 2 2 1

theorem MidBody.cap_left (h : MidBody K) : ML ∈ cap K :=
  mem_cap.mpr ⟨h.left,by norm_num [zCoord,ML]⟩

theorem MidBody.cap_bottom (h : MidBody K) : MB ∈ cap K :=
  mem_cap.mpr ⟨h.bottom,by norm_num [zCoord,MB]⟩

theorem MidBody.cap_bounds (h : MidBody K) (hp : p ∈ cap K) :
    0 ≤ zCoord p ∧ zCoord p ≤ 1 ∧ -(1-zCoord p) ≤ tCoord p ∧ tCoord p ≤ 1-zCoord p := by
  obtain ⟨hp,hz⟩ := mem_cap.mp hp
  obtain ⟨hx,_,hy,_⟩ := mem_square.mp (h.box hp)
  exact ⟨hz,by unfold zCoord; linarith,by unfold zCoord tCoord; linarith,
    by unfold zCoord tCoord; linarith⟩

theorem capArea_nonneg (K : Set Plane) : 0 ≤ capArea K := mul_nonneg (by norm_num) (area_nonneg _)

theorem MidBody.capArea_le (h : MidBody K) : capArea K ≤ 1 := by
  let O : Plane := ![0,0]
  have hsub : cap K ⊆ triangle O MB ML := by
    intro p hp
    obtain ⟨hp,hz⟩ := mem_cap.mp hp
    obtain ⟨hx,_,hy,_⟩ := mem_square.mp (h.box hp)
    apply mem_of_turn (body_triangle O MB ML).cv (A := O) (B := MB) (C := ML)
    · exact subset_convexHull _ _ (by simp)
    · exact subset_convexHull _ _ (by simp)
    · exact subset_convexHull _ _ (by simp)
    all_goals
      unfold zCoord at hz
      norm_num [turn,O,MB,ML]
    all_goals linarith
  have he := area_mono (body_triangle O MB ML).cp hsub
  rw [area_triangle] at he
  norm_num [turn,O,MB,ML] at he
  unfold capArea
  linarith

theorem MidBody.cap_partition (h : MidBody K) :
    capArea K = 8*area (cell K (1/2) (1/2)) - 1 := by
  let C : Plane := ![1/2,1/2]
  have hm : C ∈ K := horizontal_mem h.cv h.left h.right (by norm_num) (by norm_num)
  have hc := h.toBody.cell_body (1/2) (1/2)
  have hlo : below (cell K (1/2) (1/2)) 2 2 1 = cap K := by
    ext p
    simp only [cap,below,mem_inter_iff,mem_cell,mem_ofPred_eq,level]
    constructor
    · exact fun hp ↦ ⟨hp.1.1,hp.2⟩
    · rintro ⟨hp,hz⟩
      obtain ⟨hx,_,hy,_⟩ := mem_square.mp (h.box hp)
      exact ⟨⟨hp,by linarith,by linarith⟩,hz⟩
  have hhi : above (cell K (1/2) (1/2)) 2 2 1 = triangle MB C ML := by
    apply Subset.antisymm
    · intro p hp
      simp only [above,mem_inter_iff,mem_cell,mem_ofPred_eq,level] at hp
      apply mem_of_turn (body_triangle MB C ML).cv (A := MB) (B := C) (C := ML)
      · exact subset_convexHull _ _ (by simp)
      · exact subset_convexHull _ _ (by simp)
      · exact subset_convexHull _ _ (by simp)
      all_goals norm_num [turn,MB,C,ML]
      all_goals linarith
    · apply triangle_subset (hc.cutHigh 2 2 1).cv
      · exact ⟨mem_cell.mpr ⟨h.bottom, by norm_num [MB], by norm_num [MB]⟩,by norm_num [level,MB]⟩
      · exact ⟨mem_cell.mpr ⟨hm,by norm_num [C],by norm_num [C]⟩,by norm_num [level,C]⟩
      · exact ⟨mem_cell.mpr ⟨h.left,by norm_num [ML],by norm_num [ML]⟩,by norm_num [level,ML]⟩
  have he := hc.cut (r := 2) (s := 2) (Or.inl (by norm_num)) 1
  rw [hlo,hhi,area_triangle] at he
  norm_num [turn,MB,C,ML] at he
  unfold capArea
  linarith

theorem MidBody.total_eq (h : MidBody K) : capTotal K = 8*(area K-1/2) := by
  have he := h.toBody.cells (1/2) (1/2)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at he
  unfold capTotal
  rw [h.cap_partition,h.reflectX.cap_partition,h.reflectXY.cap_partition,h.reflectY.cap_partition]
  linarith

/-- The original frame forces two extra contacts in the first cap, and
one each in the two adjacent caps. -/
theorem Frame.forced (h : Frame K a b) (ha : a ≤ 1/2) (hb : b ≤ 1/2) :
    2*((1-2*a)+(1-2*b))-(1-2*a)*(1-2*b) ≤ capTotal (midpointHull K) := by
  have H := h.midBody
  have ha' : 0 ≤ zCoord ![0,a] := by simp only [zCoord,Matrix.cons_val_zero,Matrix.cons_val_one]; linarith
  have hb' : 0 ≤ zCoord ![b,0] := by simp only [zCoord,Matrix.cons_val_zero,Matrix.cons_val_one]; linarith
  have h₀ := H.cap_body.four (mem_cap.mpr ⟨h.midpoint.left,ha'⟩)
    (mem_cap.mpr ⟨h.midpoint.bottom,hb'⟩) H.cap_bottom H.cap_left
  have h₁ := H.reflectX.cap_body.tri (mem_cap.mpr ⟨h.midpoint.reflectX.left,ha'⟩)
    H.reflectX.cap_bottom H.reflectX.cap_left
  have h₃ := H.reflectY.cap_body.tri (mem_cap.mpr ⟨h.midpoint.reflectY.bottom,hb'⟩)
    H.reflectY.cap_bottom H.reflectY.cap_left
  have h₂ := capArea_nonneg (opposite '' midpointHull K)
  simp only [turn,MB,ML,Matrix.cons_val_zero,Matrix.cons_val_one] at h₀ h₁ h₃
  unfold capTotal
  unfold capArea at h₂ ⊢
  linarith only [h₀,h₁,h₂,h₃]

/-! ## The area-preserving accounting for signed polygon inequalities -/

/-- Tangential position and height, with absolute Jacobian eight. -/
def capChart := coord 2 (-2) (-2) (-2) 0 1

theorem capChart_apply (p : Plane) : capChart p = ![tCoord p,zCoord p] := by
  apply plane_ext <;> simp [capChart,tCoord,zCoord] <;> ring

theorem capChart_area (K : Set Plane) : area (capChart '' cap K) = capArea K := by
  rw [area_affine]
  norm_num [capArea,capChart]

theorem MidBody.height_le (h : MidBody K) (hp : p ∈ cap K) : zCoord p ≤ capArea K := by
  have ht := h.cap_body.tri h.cap_left hp h.cap_bottom
  simp only [turn,ML,MB,Matrix.cons_val_zero,Matrix.cons_val_one] at ht
  unfold zCoord capArea
  linarith only [ht]

end KuperbergQuadrilateral
