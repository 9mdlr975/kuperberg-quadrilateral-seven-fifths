module

public import KuperbergQuadrilateral.CapAreas

@[expose] public section

/-!
# Support depths and the choice of corner coordinates

For a positive normal with smaller coordinate one, the local depth is
attained in the closed corner cap. Reflections put a largest diagonal depth
at the origin. Interchanging coordinates orders its two neighbours.
-/

open Set MeasureTheory
noncomputable section
namespace KuperbergQuadrilateral

variable {K : Set Plane} {r s : ℝ} {p : Plane}

structure Normal (r s : ℝ) : Prop where
  x : 1 ≤ r
  y : 1 ≤ s
  unit : r = 1 ∨ s = 1

theorem normalM : Normal 1 1 := ⟨le_rfl,le_rfl,Or.inl rfl⟩
theorem normalD : Normal 1 2 := ⟨le_rfl,by norm_num,Or.inl rfl⟩
theorem normalE : Normal 2 1 := ⟨by norm_num,le_rfl,Or.inr rfl⟩

def score (r s : ℝ) (p : Plane) := 1-2*level r s p
def depth (K : Set Plane) (r s : ℝ) := sSup (score r s '' K)

theorem score_one (p : Plane) : score 1 1 p = zCoord p := by
  unfold score level zCoord
  ring

theorem Normal.score_le (n : Normal r s) (hp : p ∈ square) : score r s p ≤ zCoord p := by
  obtain ⟨hx,_,hy,_⟩ := mem_square.mp hp
  unfold score level zCoord
  linarith only [mul_le_mul_of_nonneg_right n.x hx,mul_le_mul_of_nonneg_right n.y hy]

theorem MidBody.support (h : MidBody K) (n : Normal r s) :
    (∃ p ∈ cap K, depth K r s = score r s p) ∧ (∀ p ∈ K, score r s p ≤ depth K r s) ∧
    0 ≤ depth K r s ∧ depth K r s ≤ 1 := by
  have hs : Continuous (score r s) :=
    continuous_const.sub (continuous_const.mul (level_continuous _ _))
  obtain ⟨p,hp,hmax⟩ := h.cp.exists_isMaxOn ⟨_,h.left⟩ hs.continuousOn
  have he : depth K r s = score r s p := by
    exact IsGreatest.csSup_eq ⟨mem_image_of_mem _ hp, by
      rintro _ ⟨q,hq,rfl⟩
      exact hmax hq⟩
  have hz : 0 ≤ score r s p := by
    rcases n.unit with h₁|h₁
    · simpa [score,level,h₁,MB] using hmax h.bottom
    · simpa [score,level,h₁,ML] using hmax h.left
  have hc := n.score_le (h.box hp)
  have hmem := mem_cap.mpr ⟨hp,hz.trans hc⟩
  rw [he]
  exact ⟨⟨_,hmem,rfl⟩,fun _ hq ↦ hmax hq,hz,hc.trans (h.cap_bounds hmem).2.1⟩

theorem MidBody.depth_bounds (h : MidBody K) (n : Normal r s) :
    0 ≤ depth K r s ∧ depth K r s ≤ 1 := (h.support n).2.2

theorem MidBody.le_depth (h : MidBody K) (n : Normal r s) (hp : p ∈ K) :
    score r s p ≤ depth K r s := (h.support n).2.1 _ hp

theorem MidBody.max_point (h : MidBody K) (n : Normal r s) :
    ∃ p ∈ cap K, depth K r s = score r s p := (h.support n).1

theorem MidBody.diagonal_le (h : MidBody K) : depth K 1 1 ≤ capArea K := by
  obtain ⟨p,hp,he⟩ := h.max_point normalM
  rw [he,score_one]
  exact h.height_le hp

/-- Counterclockwise local coordinates, starting at the lower left. -/
def corner (K : Set Plane) : ℕ → Set Plane
  | 0 => K
  | 1 => flipX '' K
  | 2 => opposite '' K
  | _ => flipY '' K

theorem MidBody.corner_body (h : MidBody K) (i : ℕ) : MidBody (corner K i) := by
  match i with
  | 0 => exact h
  | 1 => exact h.reflectX
  | 2 => exact h.reflectXY
  | _+3 => exact h.reflectY

theorem image_XX (K : Set Plane) : flipX '' (flipX '' K) = K := by
  rw [image_image]
  simp

theorem image_YY (K : Set Plane) : flipY '' (flipY '' K) = K := by
  rw [image_image]
  simp

theorem image_XY (K : Set Plane) : flipX '' (flipY '' K) = opposite '' K := by
  rw [image_image]
  exact image_congr (by intro p _; simp)

theorem image_YX (K : Set Plane) : flipY '' (flipX '' K) = opposite '' K :=
  (opposite_image K).symm

theorem image_OX (K : Set Plane) : opposite '' (flipX '' K) = flipY '' K := by
  rw [opposite_image, image_XX]

theorem image_OY (K : Set Plane) : opposite '' (flipY '' K) = flipX '' K := by
  rw [← image_XY, image_YY]

theorem image_XO (K : Set Plane) : flipX '' (opposite '' K) = flipY '' K := by
  rw [← image_XY, image_XX]

theorem image_YO (K : Set Plane) : flipY '' (opposite '' K) = flipX '' K := by
  rw [opposite_image, image_YY]

theorem image_OO (K : Set Plane) : opposite '' (opposite '' K) = K := by
  rw [opposite_image, image_XO, image_YY]

theorem swap_depth (K : Set Plane) : depth (swapXY '' K) r s = depth K s r := by
  unfold depth
  rw [image_image]
  congr 1
  exact image_congr (by intro p _; simp [score,level,add_comm])

theorem image_Xswap (K : Set Plane) : flipX '' (swapXY '' K) = swapXY '' (flipY '' K) := by
  rw [image_image, image_image]
  exact image_congr (by intro p _; simp)

theorem image_Yswap (K : Set Plane) : flipY '' (swapXY '' K) = swapXY '' (flipX '' K) := by
  rw [image_image, image_image]
  exact image_congr (by intro p _; simp)

theorem image_Oswap (K : Set Plane) :
    opposite '' (swapXY '' K) = swapXY '' (opposite '' K) := by
  rw [image_image, image_image]
  exact image_congr (by intro p _; simp)

structure Sorted (K : Set Plane) : Prop extends MidBody K where
  ord01 : depth (flipX '' K) 1 1 ≤ depth K 1 1
  ord02 : depth (opposite '' K) 1 1 ≤ depth K 1 1
  ord13 : depth (flipY '' K) 1 1 ≤ depth (flipX '' K) 1 1

theorem MidBody.sort (h : MidBody K) :
    ∃ S, Sorted S ∧ area S = area K ∧ ∀ t, Enclosed S t → Enclosed K t := by
  have orient {U : Set Plane} (hu : MidBody U) (ha : area U = area K)
      (pull : ∀ t, Enclosed U t → Enclosed K t)
      (hx : depth (flipX '' U) 1 1 ≤ depth U 1 1)
      (ho : depth (opposite '' U) 1 1 ≤ depth U 1 1)
      (hy : depth (flipY '' U) 1 1 ≤ depth U 1 1) :
      ∃ S, Sorted S ∧ area S = area K ∧ ∀ t, Enclosed S t → Enclosed K t := by
    rcases le_total (depth (flipY '' U) 1 1) (depth (flipX '' U) 1 1) with he|he
    · exact ⟨U,⟨hu,hx,ho,he⟩,ha,pull⟩
    · refine ⟨swapXY '' U,⟨hu.swap,?_,?_,?_⟩,(area_swapXY U).trans ha,
        fun t ht ↦ pull t (ht.pull_unit (by simp))⟩
      · rwa [image_Xswap, swap_depth, swap_depth]
      · rwa [image_Oswap, swap_depth, swap_depth]
      · rwa [image_Xswap, image_Yswap, swap_depth, swap_depth]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 4 ↦ depth (corner K i) 1 1) Finset.univ_nonempty
  have h₀ := hi 0 (Finset.mem_univ _)
  have h₁ := hi 1 (Finset.mem_univ _)
  have h₂ := hi 2 (Finset.mem_univ _)
  have h₃ := hi 3 (Finset.mem_univ _)
  fin_cases i
  · exact orient h rfl (fun _ ht ↦ ht) h₁ h₂ h₃
  · exact orient h.reflectX (area_flipX K) (fun _ ht ↦ ht.pull_unit (by simp))
      (by rw [image_XX]; exact h₀) (by rw [image_OX]; exact h₃) (by rw [image_YX]; exact h₂)
  · exact orient h.reflectXY (area_opposite K)
      (fun _ ht ↦ by rw [opposite_image] at ht; exact (ht.pull_unit (by simp)).pull_unit (by simp))
      (by rw [image_XO]; exact h₃) (by rw [image_OO]; exact h₀) (by rw [image_YO]; exact h₁)
  · exact orient h.reflectY (area_flipY K) (fun _ ht ↦ ht.pull_unit (by simp))
      (by rw [image_XY]; exact h₂) (by rw [image_OY]; exact h₁) (by rw [image_YY]; exact h₀)

end KuperbergQuadrilateral
