module

public import KuperbergQuadrilateral.Trapezoids

@[expose] public section

/-!
# The four translated frame sides

Cutting at the frame's two diagonals gives four cells. In each cell we
inscribe two triangles, one with a vertex on an outer support. The resulting
octagon controls the area of the intersections of the four supports.
-/

open Set MeasureTheory
noncomputable section
namespace KuperbergQuadrilateral

variable {K : Set Plane} {a b c d e f : ℝ}

def opposite := flipY.comp flipX

@[simp] theorem opposite_apply (p : Plane) : opposite p = ![1-p 0,1-p 1] := by
  simp [opposite]

theorem opposite_image (K : Set Plane) : opposite '' K = flipY '' (flipX '' K) :=
  image_comp flipY flipX K

@[simp] theorem area_opposite (K : Set Plane) : area (opposite '' K) = area K := by
  rw [opposite_image, area_flipY, area_flipX]

theorem opposite_box (h : K ⊆ square) : opposite '' K ⊆ square := by
  rw [opposite_image]
  exact flipY_box (flipX_box h)

theorem Frame.opposite_frame (h : Frame K a b) : Frame (opposite '' K) (1-a) (1-b) := by
  rw [opposite_image]
  exact h.reflectX.reflectY

/-- The lower left cell in local coordinates, cut at height `a` and abscissa `b`. -/
def cell (K : Set Plane) (a b : ℝ) := below (below K 1 0 b) 0 1 a

theorem Body.cell_body (h : Body K) (a b : ℝ) : Body (cell K a b) :=
  (h.cutLow 1 0 b).cutLow 0 1 a

theorem mem_cell {p : Plane} : p ∈ cell K a b ↔ p ∈ K ∧ p 0 ≤ b ∧ p 1 ≤ a := by
  simp [cell, below, level, and_assoc]

theorem cell_flipX (K : Set Plane) (a b : ℝ) :
    cell (flipX '' K) a (1-b) = flipX '' below (above K 1 0 b) 0 1 a := by
  ext p
  rw [mem_cell]
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hx,hy⟩
    simp only [flipX_apply,Matrix.cons_val_zero,Matrix.cons_val_one,sub_le_sub_iff_left] at hx hy
    exact ⟨q,by simp [below,above,level,hq,hx,hy],rfl⟩
  · rintro ⟨q,hq,rfl⟩
    simp [below,above,level] at hq
    refine ⟨⟨q,hq.1.1,rfl⟩,?_⟩
    rw [flipX_apply]
    exact ⟨sub_le_sub_left hq.1.2 1,hq.2⟩

theorem cell_flipY (K : Set Plane) (a b : ℝ) :
    cell (flipY '' K) (1-a) b = flipY '' above (below K 1 0 b) 0 1 a := by
  ext p
  rw [mem_cell]
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hx,hy⟩
    simp only [flipY_apply,Matrix.cons_val_zero,Matrix.cons_val_one,sub_le_sub_iff_left] at hx hy
    exact ⟨q,by simp [below,above,level,hq,hx,hy],rfl⟩
  · rintro ⟨q,hq,rfl⟩
    simp [below,above,level] at hq
    refine ⟨⟨q,hq.1.1,rfl⟩,?_⟩
    rw [flipY_apply]
    exact ⟨hq.1.2,sub_le_sub_left hq.2 1⟩

theorem cell_opposite (K : Set Plane) (a b : ℝ) :
    cell (opposite '' K) (1-a) (1-b) = opposite '' above (above K 1 0 b) 0 1 a := by
  ext p
  rw [mem_cell]
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hx,hy⟩
    simp only [opposite_apply,Matrix.cons_val_zero,Matrix.cons_val_one,sub_le_sub_iff_left] at hx hy
    exact ⟨q,by simp [above,level,hq,hx,hy],rfl⟩
  · rintro ⟨q,hq,rfl⟩
    simp [above,level] at hq
    refine ⟨⟨q,hq.1.1,rfl⟩,?_⟩
    rw [opposite_apply]
    exact ⟨sub_le_sub_left hq.1.2 1,sub_le_sub_left hq.2 1⟩

theorem Body.cells (h : Body K) (a b : ℝ) :
    area (cell K a b) + area (cell (flipX '' K) a (1-b)) +
      area (cell (opposite '' K) (1-a) (1-b)) + area (cell (flipY '' K) (1-a) b) = area K := by
  rw [cell_flipX, cell_flipY, cell_opposite, area_flipX, area_flipY, area_opposite]
  unfold cell
  linarith only [h.cut (r := 1) (s := 0) (Or.inl one_ne_zero) b,
    (h.cutLow 1 0 b).cut (r := 0) (s := 1) (Or.inr one_ne_zero) a,
    (h.cutHigh 1 0 b).cut (r := 0) (s := 1) (Or.inr one_ne_zero) a]

/-- A local support parallel to the frame side and a point of contact. -/
structure SideContact (K : Set Plane) (a b c : ℝ) : Prop where
  lo : 0 ≤ c
  hi : c ≤ 1
  support : ∀ p ∈ K, a*b*(1-c) ≤ a*p 0+b*p 1
  attained : ∃ p ∈ K, a*b*(1-c) = a*p 0+b*p 1

theorem Frame.contact (h : Frame K a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ c, SideContact K a b c := by
  obtain ⟨P,hP,hmin⟩ := h.cp.exists_isMinOn ⟨_,h.left⟩ (level_continuous a b).continuousOn
  have h₁ : a*P 0 + b*P 1 ≤ a*b := by
    simpa [level,mul_comm b a] using hmin h.left
  obtain ⟨hx,_,hy,_⟩ := mem_square.mp (h.box hP)
  have h₂ := mul_nonneg ha.le hx
  have h₃ := mul_nonneg hb.le hy
  have hw := mul_pos ha hb
  let c := 1 - (a*P 0+b*P 1)/(a*b)
  have he : a*b*(1-c) = a*P 0+b*P 1 := by
    unfold c
    rw [sub_sub_cancel,mul_div_cancel₀ _ hw.ne']
  refine ⟨c, sub_nonneg.mpr ((div_le_one hw).mpr h₁),
    sub_le_self _ (div_nonneg (add_nonneg h₂ h₃) hw.le), ?_, ?_⟩
  · intro p hp
    rw [he]
    exact hmin hp
  · exact ⟨P,hP,he⟩

theorem SideContact.inner (hc : SideContact K a b c) (h : Frame K a b)
    (ha : 0 < a) (hb : 0 < b) : a*b*(1+c) ≤ 2*area (cell K a b) := by
  obtain ⟨P,hP,he⟩ := hc.attained
  obtain ⟨hx,_,hy,_⟩ := mem_square.mp (h.box hP)
  have hw := mul_nonneg (mul_nonneg ha.le hb.le) hc.lo
  have hx' : P 0 ≤ b := le_of_mul_le_mul_left (by linarith [mul_nonneg hb.le hy]) ha
  have hy' : P 1 ≤ a := le_of_mul_le_mul_left (by linarith [mul_nonneg ha.le hx]) hb
  have ho := horizontal_mem h.cv h.left h.right hb.le h.b_bounds.2
  have hh := (h.toBody.cell_body a b).four
    (mem_cell.mpr ⟨h.left,hb.le,le_refl a⟩) (mem_cell.mpr ⟨hP,hx',hy'⟩)
    (mem_cell.mpr ⟨h.bottom,le_refl b,ha.le⟩) (mem_cell.mpr ⟨ho,le_refl b,le_refl a⟩)
  simp only [turn,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  linarith only [hh,he]

/-- Area of the inscribed frame with its four contact triangles. -/
def octagon (a b c d e f : ℝ) :=
  (1 + a*b*c + a*(1-b)*d + (1-a)*(1-b)*e + (1-a)*b*f)/2

theorem octagon_bounds (h : Frame K a b) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1)
    (hc : SideContact K a b c) (hd : SideContact (flipX '' K) a (1-b) d)
    (he : SideContact (opposite '' K) (1-a) (1-b) e)
    (hf : SideContact (flipY '' K) (1-a) b f) :
    0 ≤ octagon a b c d e f ∧ octagon a b c d e f ≤ area K := by
  unfold octagon
  constructor
  · have hu := sub_nonneg.mpr h.a_bounds.2
    have hv := sub_nonneg.mpr h.b_bounds.2
    have := hc.lo
    have := hd.lo
    have := he.lo
    have := hf.lo
    positivity
  · linarith only [hc.inner h ha hb,hd.inner h.reflectX ha (sub_pos.mpr hb'),
      he.inner h.opposite_frame (sub_pos.mpr ha') (sub_pos.mpr hb'),
      hf.inner h.reflectY (sub_pos.mpr ha') hb,h.toBody.cells a b]

/-- The four frame points alternating with the four points of contact. -/
def O_in (a b : ℝ) (P Q R S : Plane) :=
  convexHull ℝ {![0,a],P,![b,0],Q,![1,a],R,![b,1],S}

theorem inscribed_octagon (h : Frame K a b) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1)
    (hc : SideContact K a b c) (hd : SideContact (flipX '' K) a (1-b) d)
    (he : SideContact (opposite '' K) (1-a) (1-b) e)
    (hf : SideContact (flipY '' K) (1-a) b f) :
    ∃ P Q R S, O_in a b P Q R S ⊆ K ∧
      0 ≤ octagon a b c d e f ∧ octagon a b c d e f ≤ area (O_in a b P Q R S) := by
  obtain ⟨P,hP,hc'⟩ := hc.attained
  obtain ⟨_,⟨Q,hQ,rfl⟩,hd'⟩ := hd.attained
  obtain ⟨_,⟨R,hR,rfl⟩,he'⟩ := he.attained
  obtain ⟨_,⟨S,hS,rfl⟩,hf'⟩ := hf.attained
  let H := O_in a b P Q R S
  have hi : H ⊆ K := convexHull_min (by
    simp [insert_subset_iff, singleton_subset_iff, h.left,h.bottom,h.right,h.top,hP,hQ,hR,hS]) h.cv
  have frm : Frame H a b := by
    refine ⟨body_hull (by simp), hi.trans h.box,?_,?_,?_,?_⟩ <;>
      exact subset_convexHull _ _ (by simp)
  have p : P ∈ H := subset_convexHull _ _ (by simp)
  have q : Q ∈ H := subset_convexHull _ _ (by simp)
  have r : R ∈ H := subset_convexHull _ _ (by simp)
  have s : S ∈ H := subset_convexHull _ _ (by simp)
  refine ⟨P,Q,R,S,hi,octagon_bounds frm ha ha' hb hb' ?_ ?_ ?_ ?_⟩
  · exact ⟨hc.lo,hc.hi,fun z hz ↦ hc.support z (hi hz),P,p,hc'⟩
  · exact ⟨hd.lo,hd.hi,fun z hz ↦ hd.support z (image_mono hi hz),_,⟨Q,q,rfl⟩,hd'⟩
  · exact ⟨he.lo,he.hi,fun z hz ↦ he.support z (image_mono hi hz),_,⟨R,r,rfl⟩,he'⟩
  · exact ⟨hf.lo,hf.hi,fun z hz ↦ hf.support z (image_mono hi hz),_,⟨S,s,rfl⟩,hf'⟩

namespace Side

def PA (a b c f : ℝ) : Plane :=
  ![-b*(a*c+(1-a)*f), a+a*(1-a)*(f-c)]

def PB (a b c d : ℝ) : Plane :=
  ![b+b*(1-b)*(d-c), -a*(b*c+(1-b)*d)]

def PG (a b d e : ℝ) : Plane :=
  ![1+(1-b)*(a*d+(1-a)*e), a+a*(1-a)*(e-d)]

def PD (a b e f : ℝ) : Plane :=
  ![b+b*(1-b)*(e-f), 1+(1-a)*(b*f+(1-b)*e)]

def Q_side (a b c d e f : ℝ) :=
  quad (PA a b c f) (PB a b c d) (PG a b d e) (PD a b e f)

def factor (a b c d f : ℝ) :=
  (1-c) + (a+b)*c + (1-b)*d + (1-a)*f

theorem factor_pos (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hf : 0 ≤ f) : 0 < factor a b c d f := by
  have hp : 0 < 1-c + (a+b)*c := by
    rcases hc'.eq_or_lt with h|h
    · subst c; simpa using add_pos ha hb
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg (add_pos ha hb).le hc)
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg hp (mul_nonneg (sub_nonneg.mpr hb'.le) hd))
    (mul_nonneg (sub_nonneg.mpr ha'.le) hf)

/-- Each new side has the same inward half-plane test as the corresponding
translated frame side, up to a positive multiplier. -/
theorem edgeAB (p : Plane) : turn (PA a b c f) (PB a b c d) p =
    factor a b c d f * (a*p 0 + b*p 1 - a*b*(1-c)) := by
  simp only [turn,PA,PB,factor,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem edgeBG (p : Plane) : turn (PB a b c d) (PG a b d e) p =
    factor a (1-b) d c e * (a*(1-p 0) + (1-b)*p 1 - a*(1-b)*(1-d)) := by
  simp only [turn,PB,PG,factor,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem edgeGD (p : Plane) : turn (PG a b d e) (PD a b e f) p =
    factor (1-a) (1-b) e f d * ((1-a)*(1-p 0) + (1-b)*(1-p 1) - (1-a)*(1-b)*(1-e)) := by
  simp only [turn,PG,PD,factor,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem edgeDA (p : Plane) : turn (PD a b e f) (PA a b c f) p =
    factor (1-a) b f e c * ((1-a)*p 0 + b*(1-p 1) - (1-a)*b*(1-f)) := by
  simp only [turn,PD,PA,factor,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem turnB : turn (PA a b c f) (PB a b c d) (PG a b d e) =
    factor a b c d f * (a * factor a (1-b) d c e) := by
  rw [edgeAB]
  congr 1
  simp only [PG,factor,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem turnG : turn (PB a b c d) (PG a b d e) (PD a b e f) =
    factor a (1-b) d c e * ((1-b) * factor (1-a) (1-b) e f d) := by
  rw [edgeBG]
  congr 1
  simp only [PD,factor,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem turnD : turn (PG a b d e) (PD a b e f) (PA a b c f) =
    factor (1-a) (1-b) e f d * ((1-a) * factor (1-a) b f e c) := by
  rw [edgeGD]
  congr 1
  simp only [PA,factor,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem turnA : turn (PD a b e f) (PA a b c f) (PB a b c d) =
    factor (1-a) b f e c * (b * factor a b c d f) := by
  rw [edgeDA]
  congr 1
  simp only [PB,factor,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem side_identity (a b c d e f : ℝ) :
    (factor a b c d f * (a * factor a (1-b) d c e) +
      factor (1-a) (1-b) e f d * ((1-a) * factor (1-a) b f e c))/2 =
      2 * octagon a b c d e f ^ 2 - a*(1-a)*b*(1-b)*(c-d+e-f)^2/2 := by
  unfold factor octagon
  ring

theorem area_and_containment (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hc : SideContact K a b c) (hd : SideContact (flipX '' K) a (1-b) d)
    (he : SideContact (opposite '' K) (1-a) (1-b) e)
    (hf : SideContact (flipY '' K) (1-a) b f) :
    K ⊆ Q_side a b c d e f ∧ area (Q_side a b c d e f) =
      2 * octagon a b c d e f ^ 2 - a*(1-a)*b*(1-b)*(c-d+e-f)^2/2 := by
  have ha₁ := sub_pos.mpr ha'
  have hb₁ := sub_pos.mpr hb'
  have ha₂ : 1-a < 1 := by linarith
  have hb₂ : 1-b < 1 := by linarith
  have U := factor_pos ha ha' hb hb' hc.lo hc.hi hd.lo hf.lo
  have V := factor_pos ha ha' hb₁ hb₂ hd.lo hd.hi hc.lo he.lo
  have W := factor_pos ha₁ ha₂ hb₁ hb₂ he.lo he.hi hf.lo hd.lo
  have Z := factor_pos ha₁ ha₂ hb hb' hf.lo hf.hi he.lo hc.lo
  have tB : 0 < turn (PA a b c f) (PB a b c d) (PG a b d e) := by
    rw [turnB]
    exact mul_pos U (mul_pos ha V)
  have tD : 0 < turn (PA a b c f) (PG a b d e) (PD a b e f) := by
    rw [turn_cycle,turnD]
    exact mul_pos W (mul_pos ha₁ Z)
  constructor
  · intro p hp
    apply mem_quad tB tD
    · rw [edgeAB]
      exact mul_nonneg U.le (sub_nonneg.mpr (hc.support p hp))
    · rw [edgeBG]
      have hs := hd.support _ (mem_image_of_mem flipX hp)
      rw [flipX_apply] at hs
      exact mul_nonneg V.le (sub_nonneg.mpr hs)
    · rw [edgeGD]
      have hs := he.support _ (mem_image_of_mem opposite hp)
      rw [opposite_apply] at hs
      exact mul_nonneg W.le (sub_nonneg.mpr hs)
    · rw [edgeDA]
      have hs := hf.support _ (mem_image_of_mem flipY hp)
      rw [flipY_apply] at hs
      exact mul_nonneg Z.le (sub_nonneg.mpr hs)
  · unfold Q_side
    rw [area_quad tB tD]
    · rw [turnB,turn_cycle (PA a b c f) (PG a b d e),turnD,side_identity]
    · rw [turnG]
      exact (mul_pos V (mul_pos hb₁ W)).le
    · rw [turnA]
      exact (mul_pos Z (mul_pos hb U)).le

end Side

/-- Positive frame heights are required before the four corner supports are used. -/
theorem Frame.side_enclosure (h : Frame K a b) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) : ∃ t, Enclosed K t ∧ t ≤ 2*area K^2 := by
  obtain ⟨c,hc⟩ := h.contact ha hb
  obtain ⟨d,hd⟩ := h.reflectX.contact ha (sub_pos.mpr hb')
  obtain ⟨e,he⟩ := h.opposite_frame.contact (sub_pos.mpr ha') (sub_pos.mpr hb')
  obtain ⟨f,hf⟩ := h.reflectY.contact (sub_pos.mpr ha') hb
  obtain ⟨hs,hq⟩ := Side.area_and_containment ha ha' hb hb' hc hd he hf
  refine ⟨_,Enclosed.of_quad hs hq,?_⟩
  obtain ⟨_,_,_,_,hi,h₀,ho⟩ := inscribed_octagon h ha ha' hb hb' hc hd he hf
  have h₁ := ho.trans (area_mono h.cp hi)
  have h₂ : 0 ≤ a*(1-a)*b*(1-b)*(c-d+e-f)^2 := by
    have := sub_pos.mpr ha'
    have := sub_pos.mpr hb'
    positivity
  nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr h₁) (add_nonneg (area_nonneg K) h₀)]

end KuperbergQuadrilateral
