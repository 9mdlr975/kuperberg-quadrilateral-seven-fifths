module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-!
# Area in the affine plane

We work in product coordinates, with the usual Lebesgue measure. The coordinate
equivalence with the Euclidean plane preserves this measure. All area comparisons
below take place in compact sets, so we may work over the reals.
-/

open Set MeasureTheory
noncomputable section
namespace KuperbergQuadrilateral

abbrev Plane := Fin 2 → ℝ
abbrev area (K : Set Plane) : ℝ := volume.real K

/-- A compact convex set, possibly of zero area. -/
structure Body (K : Set Plane) : Prop where
  cv : Convex ℝ K
  cp : IsCompact K

variable {K S T : Set Plane} {A B C D P : Plane} {a b c d r s : ℝ}

theorem plane_ext {P Q : Plane} (hx : P 0 = Q 0) (hy : P 1 = Q 1) : P = Q := by
  funext i
  fin_cases i
  · exact hx
  · exact hy

@[simp] theorem vec_eta (P : Plane) : ![P 0, P 1] = P := plane_ext rfl rfl

theorem area_nonneg (K : Set Plane) : 0 ≤ area K := measureReal_nonneg

theorem area_mono (hc : IsCompact K) (h : S ⊆ K) : area S ≤ area K :=
  measureReal_mono h hc.measure_ne_top

theorem Body.image (h : Body K) (f : Plane →ᵃ[ℝ] Plane) : Body (f '' K) :=
  ⟨h.cv.affine_image f, h.cp.image f.continuous_of_finiteDimensional⟩

theorem body_hull (h : S.Finite) : Body (convexHull ℝ S) :=
  ⟨convex_convexHull _ _, h.isCompact_convexHull ℝ⟩

theorem area_union (hs : IsCompact S) (ht : IsCompact T) (hd : volume (S ∩ T) = 0) :
    area (S ∪ T) = area S + area T :=
  measureReal_union₀ ht.measurableSet.nullMeasurableSet hd hs.measure_ne_top ht.measure_ne_top

theorem Body.aedisjoint (hs : Body S) (ht : Body T)
    (hd : Disjoint (interior S) (interior T)) : AEDisjoint volume S T := by
  apply measure_mono_null _ (measure_union_null (hs.cv.addHaar_frontier volume)
    (ht.cv.addHaar_frontier volume))
  rintro p ⟨hp, hq⟩
  by_cases h : p ∈ interior S
  · exact Or.inr ⟨subset_closure hq, fun hz ↦ disjoint_left.mp hd h hz⟩
  · exact Or.inl ⟨subset_closure hp, h⟩

theorem area_union_of_disjoint_interior (hs : Body S) (ht : Body T)
    (hd : Disjoint (interior S) (interior T)) : area (S ∪ T) = area S + area T :=
  area_union hs.cp ht.cp (hs.aedisjoint ht hd)

/-- An affine coordinate change, with the two rows listed first. -/
def coord (a b c d u v : ℝ) : Plane →ᵃ[ℝ] Plane where
  toFun p := ![a*p 0 + b*p 1 + u, c*p 0 + d*p 1 + v]
  linear := {
    toFun := fun p ↦ ![a*p 0 + b*p 1, c*p 0 + d*p 1]
    map_add' := by intros; apply plane_ext <;> simp <;> ring
    map_smul' := by intros; apply plane_ext <;> simp <;> ring }
  map_vadd' := by intros; apply plane_ext <;> simp <;> ring

@[simp] theorem coord_x (a b c d u v : ℝ) (p : Plane) :
    coord a b c d u v p 0 = a*p 0 + b*p 1 + u := rfl

@[simp] theorem coord_y (a b c d u v : ℝ) (p : Plane) :
    coord a b c d u v p 1 = c*p 0 + d*p 1 + v := rfl

@[simp] theorem det_coord (a b c d u v : ℝ) :
    (coord a b c d u v).linear.det = a*d-b*c := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply, coord]

theorem volume_affine (f : Plane →ᵃ[ℝ] Plane) (K : Set Plane) :
    volume (f '' K) = ENNReal.ofReal |f.linear.det| * volume K := by
  have hf : (f : Plane → Plane) = (fun p ↦ p + f 0) ∘ f.linear := by
    funext p
    simpa using f.map_vadd (0 : Plane) p
  rw [hf, image_comp, image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap]

theorem area_affine (f : Plane →ᵃ[ℝ] Plane) (K : Set Plane) :
    area (f '' K) = |f.linear.det| * area K := by
  simp only [area, measureReal_def, volume_affine, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- A linear functional used for cutting sets into two pieces. -/
def level (r s : ℝ) (p : Plane) : ℝ := r*p 0 + s*p 1

theorem level_linear (r s : ℝ) : IsLinearMap ℝ (level r s) := by
  constructor <;> intros <;> simp [level] <;> ring

theorem level_continuous (r s : ℝ) : Continuous (level r s) := by
  unfold level
  fun_prop

theorem level_null (h : r ≠ 0 ∨ s ≠ 0) (c : ℝ) :
    volume {p : Plane | level r s p = c} = 0 := by
  let L : AffineSubspace ℝ Plane :=
    ⟨{p | level r s p = c}, by
      intro t p q z hp hq hz
      simp only [mem_ofPred_eq, level, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.sub_apply] at *
      linear_combination t * hp - t * hq + hz⟩
  apply Measure.addHaar_affineSubspace volume L
  intro hL
  have hh (p : Plane) : level r s p = c := show p ∈ L by simp [hL]
  have h0 := hh ![0,0]
  have h1 := hh ![1,0]
  have h2 := hh ![0,1]
  simp [level] at h0 h1 h2
  rcases h with h | h <;> exact h (by linarith)

def below (K : Set Plane) (r s c : ℝ) := K ∩ {p | level r s p ≤ c}
def above (K : Set Plane) (r s c : ℝ) := K ∩ {p | c ≤ level r s p}

theorem Body.cutLow (h : Body K) (r s c : ℝ) : Body (below K r s c) :=
  ⟨h.cv.inter (convex_halfSpace_le (level_linear r s) c),
   h.cp.inter_right (isClosed_le (level_continuous r s) continuous_const)⟩

theorem Body.cutHigh (h : Body K) (r s c : ℝ) : Body (above K r s c) :=
  ⟨h.cv.inter (convex_halfSpace_ge (level_linear r s) c),
   h.cp.inter_right (isClosed_le continuous_const (level_continuous r s))⟩

theorem Body.cut (hK : Body K) (h : r ≠ 0 ∨ s ≠ 0) (c : ℝ) :
    area (below K r s c) + area (above K r s c) = area K := by
  have hz : volume (below K r s c ∩ above K r s c) = 0 :=
    measure_mono_null (fun _ hp ↦ le_antisymm hp.1.2 hp.2.2) (level_null h c)
  rw [← area_union (hK.cutLow r s c).cp (hK.cutHigh r s c).cp hz]
  have he : below K r s c ∪ above K r s c = K := by
    ext p
    simp [below, above, ← and_or_left, le_total]
  rw [he]

/-- Signed doubled area, positive for counterclockwise triples. -/
def turn (A B C : Plane) := (B 0-A 0)*(C 1-A 1) - (B 1-A 1)*(C 0-A 0)

theorem turn_cycle (A B C : Plane) : turn A B C = turn B C A := by unfold turn; ring
theorem turn_swap (A B C : Plane) : turn A B C = -turn B A C := by unfold turn; ring
@[simp] theorem turn_left (A B : Plane) : turn A B A = 0 := by simp [turn]
@[simp] theorem turn_right (A B : Plane) : turn A B B = 0 := by unfold turn; ring
@[simp] theorem turn_self (A B : Plane) : turn A A B = 0 := by simp [turn]

theorem turn_level (A B P : Plane) : turn A B P =
    level (A 1 - B 1) (B 0 - A 0) P - level (A 1 - B 1) (B 0 - A 0) A := by
  unfold turn level
  ring

theorem turn_ne (h : A ≠ B) : A 1 - B 1 ≠ 0 ∨ B 0 - A 0 ≠ 0 := by
  by_contra! hn
  exact h (plane_ext (by linarith [hn.2]) (by linarith [hn.1]))

theorem convex_left (A B : Plane) : Convex ℝ {P | 0 ≤ turn A B P} := by
  simp_rw [turn_level A B, sub_nonneg]
  exact convex_halfSpace_ge (level_linear _ _) _

def triangle (A B C : Plane) := convexHull ℝ {A,B,C}
def quad (A B C D : Plane) := convexHull ℝ {A,B,C,D}

theorem body_triangle (A B C : Plane) : Body (triangle A B C) :=
  body_hull (by simp)

theorem body_quad (A B C D : Plane) : Body (quad A B C D) :=
  body_hull (by simp)

theorem quad_eq_range (A B C D : Plane) :
    quad A B C D = convexHull ℝ (range ![A,B,C,D]) := by
  unfold quad
  congr 1
  ext x
  simp [Matrix.range_cons]
  grind

theorem triangle_subset (h : Convex ℝ K) (ha : A ∈ K) (hb : B ∈ K) (hc : C ∈ K) :
    triangle A B C ⊆ K :=
  convexHull_min (by simp [insert_subset_iff, singleton_subset_iff, ha,hb,hc]) h

theorem quad_subset (h : Convex ℝ K) (ha : A ∈ K) (hb : B ∈ K) (hc : C ∈ K) (hd : D ∈ K) :
    quad A B C D ⊆ K :=
  convexHull_min (by simp [insert_subset_iff, singleton_subset_iff, ha,hb,hc,hd]) h

theorem combo_three (h : Convex ℝ K) (ha : A ∈ K) (hb : B ∈ K) (hc : C ∈ K)
    (hx : 0 ≤ a) (hy : 0 ≤ b) (hz : 0 ≤ c) (hs : a+b+c = 1) :
    a • A + b • B + c • C ∈ K := by
  have hh := h.sum_mem (t := Finset.univ) (w := ![a,b,c]) (z := ![A,B,C])
    (by intro i _; fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_three] using hs)
    (by intro i _; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_three] using hh

/-- Barycentric coordinates certify membership in a positive triangle. -/
theorem mem_of_turn (h : Convex ℝ K) (ha : A ∈ K) (hb : B ∈ K) (hc : C ∈ K)
    (ht : 0 < turn A B C) (h₁ : 0 ≤ turn A B P)
    (h₂ : 0 ≤ turn B C P) (h₃ : 0 ≤ turn C A P) : P ∈ K := by
  have he : turn B C P / turn A B C + turn C A P / turn A B C +
      turn A B P / turn A B C = 1 := by
    field_simp
    unfold turn
    ring
  have hp := combo_three h ha hb hc (div_nonneg h₂ ht.le) (div_nonneg h₃ ht.le)
    (div_nonneg h₁ ht.le) he
  convert hp using 1
  apply plane_ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> unfold turn <;> ring

/-! ## Triangle area, including collinear triples -/

def square : Set Plane := Icc ![0,0] ![1,1]

@[simp] theorem mem_square {p : Plane} :
    p ∈ square ↔ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
  constructor
  · exact fun ⟨hl, hu⟩ ↦ ⟨hl 0, hu 0, hl 1, hu 1⟩
  · rintro ⟨hx,hx',hy,hy'⟩
    constructor <;> intro i <;> fin_cases i <;> assumption

theorem body_square : Body square := ⟨convex_Icc _ _, isCompact_Icc⟩

@[simp] theorem area_square : area square = 1 := by
  unfold square area
  rw [measureReal_def, Real.volume_Icc_pi_toReal (by intro i; fin_cases i <;> norm_num)]
  simp [Fin.prod_univ_two]

theorem triangle_unit :
    triangle ![0,0] ![1,0] ![0,1] = below square 1 1 1 := by
  apply Subset.antisymm
  · apply triangle_subset (body_square.cutLow 1 1 1).cv <;> norm_num [below, level]
  · intro P hp
    simp [below,level] at hp
    apply mem_of_turn (convex_convexHull _ _)
        (A := ![0,0]) (B := ![1,0]) (C := ![0,1])
    · exact subset_convexHull _ _ (by simp)
    · exact subset_convexHull _ _ (by simp)
    · exact subset_convexHull _ _ (by simp)
    all_goals norm_num [turn]
    all_goals linarith

theorem area_unit_triangle : area (triangle ![0,0] ![1,0] ![0,1]) = 1/2 := by
  rw [triangle_unit]
  let f := coord (-1) 0 0 (-1) 1 1
  have hf : f '' below square 1 1 1 = above square 1 1 1 := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      simp [below,level] at hq
      simp [above,level,f]
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,by linarith⟩
    · intro hp
      refine ⟨f p, ?_, ?_⟩
      · simp [above,level] at hp
        simp [below,level,f]
        exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,by linarith⟩
      · apply plane_ext <;> simp [f]
  have he := body_square.cut (r := 1) (s := 1) (Or.inl one_ne_zero) 1
  rw [← hf, area_affine, area_square] at he
  norm_num [f] at he
  linarith

theorem area_triangle (A B C : Plane) : area (triangle A B C) = |turn A B C|/2 := by
  let f := coord (B 0 - A 0) (C 0 - A 0) (B 1 - A 1) (C 1 - A 1) (A 0) (A 1)
  have h₀ : f ![0,0] = A := by apply plane_ext <;> simp [f]
  have h₁ : f ![1,0] = B := by apply plane_ext <;> simp [f]
  have h₂ : f ![0,1] = C := by apply plane_ext <;> simp [f]
  have he : f '' triangle ![0,0] ![1,0] ![0,1] = triangle A B C := by
    simp only [triangle, f.image_convexHull, image_insert_eq, image_singleton, h₀,h₁,h₂]
  rw [← he, area_affine, area_unit_triangle]
  simp only [f,det_coord,turn,mul_one_div,mul_comm (C 0 - A 0)]

/-- Sum the areas in any finite triangulation of a finite convex hull.
The triangles may share entire edges. -/
theorem area_triangulation {ι : Type*} (V : Finset Plane) (I : Finset ι) (a b c : ι → Plane)
    (cover : convexHull ℝ (V : Set Plane) = ⋃ i ∈ I, triangle (a i) (b i) (c i))
    (apart : (I : Set ι).PairwiseDisjoint (fun i ↦ interior (triangle (a i) (b i) (c i)))) :
    area (convexHull ℝ (V : Set Plane)) = ∑ i ∈ I, |turn (a i) (b i) (c i)|/2 := by
  rw [cover, area, measureReal_biUnion_finset₀ (h := fun i _ ↦
    (body_triangle (a i) (b i) (c i)).cp.measure_ne_top)]
  · exact Finset.sum_congr rfl fun _ _ ↦ area_triangle _ _ _
  · exact fun _ hi _ hj hne ↦ (body_triangle _ _ _).aedisjoint (body_triangle _ _ _)
      (apart hi hj hne)
  · exact fun _ _ ↦ (body_triangle _ _ _).cv.nullMeasurableSet volume

theorem Body.tri (h : Body K) (ha : A ∈ K) (hb : B ∈ K) (hc : C ∈ K) :
    turn A B C ≤ 2*area K := by
  have h1 := area_mono h.cp (triangle_subset h.cv ha hb hc)
  rw [area_triangle] at h1
  linarith [le_abs_self (turn A B C)]

/-- Two triangles on a common base. The signed version needs no ordering
hypotheses and is useful even when the apexes are on the same side. -/
theorem Body.pair (h : Body K) (ha : A ∈ K) (hb : B ∈ K) (hc : C ∈ K) (hd : D ∈ K) :
    turn A B C + turn B A D ≤ 2*area K := by
  rcases le_or_gt (turn A B C) 0 with hl|hl
  · linarith [h.tri hb ha hd]
  rcases le_or_gt (turn B A D) 0 with hr|hr
  · linarith [h.tri ha hb hc]
  have hn : A ≠ B := by rintro rfl; simp at hl
  let r := A 1 - B 1
  let s := B 0 - A 0
  let t := level r s A
  have hmem (p : Plane) : turn A B p = level r s p - t := turn_level A B p
  have he : level r s B = t := sub_eq_zero.mp ((hmem B).symm.trans (turn_right _ _))
  have hu := (h.cutHigh r s t).tri (A := A) (B := B) (C := C)
    ⟨ha, le_refl t⟩ ⟨hb, he.ge⟩ ⟨hc, sub_nonneg.mp ((hmem C) ▸ hl.le)⟩
  have hd' : level r s D ≤ t := by
    rw [turn_swap, hmem] at hr
    linarith
  have hv := (h.cutLow r s t).tri (A := B) (B := A) (C := D)
    ⟨hb, he.le⟩ ⟨ha, le_refl t⟩ ⟨hd, hd'⟩
  linarith [h.cut (turn_ne hn) t]

theorem Body.four (h : Body K) (ha : A ∈ K) (hb : B ∈ K) (hc : C ∈ K) (hd : D ∈ K) :
    turn A B C + turn A C D ≤ 2*area K := by
  rw [turn_cycle A B C, turn_cycle B C A]
  exact h.pair hc ha hb hd

theorem quad_vertices (A B C D : Plane) :
    A ∈ quad A B C D ∧ B ∈ quad A B C D ∧ C ∈ quad A B C D ∧ D ∈ quad A B C D := by
  refine ⟨?_,?_,?_,?_⟩ <;> exact subset_convexHull _ _ (by simp)

theorem mem_quad (h₁ : 0 < turn A B C) (h₂ : 0 < turn A C D)
    (hab : 0 ≤ turn A B P) (hbc : 0 ≤ turn B C P)
    (hcd : 0 ≤ turn C D P) (hda : 0 ≤ turn D A P) : P ∈ quad A B C D := by
  obtain ⟨ha,hb,hc,hd⟩ := quad_vertices A B C D
  have h := (body_quad A B C D).cv
  rcases le_total 0 (turn A C P) with hp | hp
  · exact mem_of_turn h ha hc hd h₂ hp hcd hda
  · exact mem_of_turn h ha hb hc h₁ hab hbc (by rwa [turn_swap, neg_nonneg])

/-- The half-plane test and shoelace rule for a strictly convex quadrilateral. -/
theorem quad_sides (habc : 0 ≤ turn A B C) (hbcd : 0 ≤ turn B C D)
    (hcda : 0 ≤ turn C D A) (hdab : 0 ≤ turn D A B) (hp : P ∈ quad A B C D) :
    0 ≤ turn A B P ∧ 0 ≤ turn B C P ∧ 0 ≤ turn C D P ∧ 0 ≤ turn D A P := by
  refine ⟨?_,?_,?_,?_⟩
  · exact quad_subset (convex_left A B) (by simp) (by simp) habc
      (by rw [mem_ofPred_eq, ← turn_cycle D]; exact hdab) hp
  · exact quad_subset (convex_left B C) (by rw [mem_ofPred_eq, ← turn_cycle A]; exact habc)
      (by simp) (by simp) hbcd hp
  · exact quad_subset (convex_left C D) hcda (by rw [mem_ofPred_eq, ← turn_cycle B]; exact hbcd)
      (by simp) (by simp) hp
  · exact quad_subset (convex_left D A) (by simp) hdab
      (by rw [mem_ofPred_eq, ← turn_cycle C]; exact hcda) (by simp) hp

theorem area_quad (h₁ : 0 < turn A B C) (h₂ : 0 < turn A C D)
    (h₃ : 0 ≤ turn B C D) (h₄ : 0 ≤ turn D A B) :
    area (quad A B C D) = (turn A B C + turn A C D)/2 := by
  obtain ⟨ha,hb,hc,hd⟩ := quad_vertices A B C D
  apply le_antisymm
  · have hs : quad A B C D ⊆ triangle A B C ∪ triangle A C D := by
      intro p hp
      obtain ⟨ab,bc,cd,da⟩ := quad_sides h₁.le h₃ (by rw [← turn_cycle A]; exact h₂.le) h₄ hp
      rcases le_total 0 (turn A C p) with hp'|hp'
      · right
        exact mem_of_turn (body_triangle A C D).cv
          (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp))
          (subset_convexHull _ _ (by simp)) h₂ hp' cd da
      · left
        exact mem_of_turn (body_triangle A B C).cv
          (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp))
          (subset_convexHull _ _ (by simp)) h₁ ab bc (by rwa [turn_swap, neg_nonneg])
    refine (area_mono ((body_triangle A B C).cp.union (body_triangle A C D).cp) hs).trans
      ((measureReal_union_le _ _).trans ?_)
    change area (triangle A B C) + area (triangle A C D) ≤ _
    rw [area_triangle, area_triangle, abs_of_pos h₁, abs_of_pos h₂]
    linarith
  · linarith [(body_quad A B C D).four ha hb hc hd]

/-! ## Enclosures and trapezoids -/

/-- A four-point enclosure of exact area `t`. -/
def Enclosed (K : Set Plane) (t : ℝ) : Prop :=
  ∃ q : Fin 4 → Plane, K ⊆ convexHull ℝ (range q) ∧ area (convexHull ℝ (range q)) = t

theorem Enclosed.mono (h : Enclosed K a) (hs : S ⊆ K) : Enclosed S a := by
  obtain ⟨q,hq,hq'⟩ := h
  exact ⟨q,hs.trans hq,hq'⟩

theorem Enclosed.of_quad (h : K ⊆ quad A B C D) (e : area (quad A B C D) = a) :
    Enclosed K a := by
  rw [quad_eq_range] at h e
  exact ⟨_,h,e⟩

theorem coord_bijective {f : Plane →ᵃ[ℝ] Plane} (hd : f.linear.det ≠ 0) :
    Function.Bijective f := by
  let g := f.linear.equivOfDetNeZero hd
  have he (p : Plane) : f p = g p + f 0 := by
    change f p = f.linear p + f 0
    simpa using f.map_vadd (0 : Plane) p
  constructor
  · intro p q h
    rw [he p, he q] at h
    exact g.injective (add_right_cancel h)
  · intro p
    refine ⟨g.symm (p - f 0), ?_⟩
    rw [he, g.apply_symm_apply, sub_add_cancel]

/-- Pull a four-point witness back through any nonsingular affine change of coordinates. -/
theorem Enclosed.pull {f : Plane →ᵃ[ℝ] Plane} (h : Enclosed (f '' K) a)
    (hd : f.linear.det ≠ 0) : Enclosed K (a / |f.linear.det|) := by
  obtain ⟨q,hq,he⟩ := h
  obtain ⟨hi,hs⟩ := coord_bijective hd
  choose v hv using fun i ↦ hs (q i)
  have hu : f '' convexHull ℝ (range v) = convexHull ℝ (range q) := by
    rw [f.image_convexHull, ← range_comp, show f ∘ v = q from funext hv]
  rw [← hu] at hq he
  rw [area_affine] at he
  exact ⟨v, (image_subset_image_iff hi).mp hq, (eq_div_iff (abs_ne_zero.mpr hd)).mpr
    ((mul_comm _ _).trans he)⟩

theorem Enclosed.pull_unit {f : Plane →ᵃ[ℝ] Plane} (h : Enclosed (f '' K) a)
    (hd : |f.linear.det| = 1) : Enclosed K a := by
  have hn : f.linear.det ≠ 0 := fun h0 ↦ by simp [h0] at hd
  simpa only [hd, div_one] using h.pull hn

theorem exists_blend {x y z : ℝ} (h : x ≤ z) (h' : z ≤ y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ a*x+b*y = z := by
  rcases (h.trans h').eq_or_lt with he|he
  · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by linarith⟩
  have hh := sub_pos.mpr he
  refine ⟨(y-z)/(y-x),(z-x)/(y-x),div_nonneg (sub_nonneg.mpr h') hh.le,
    div_nonneg (sub_nonneg.mpr h) hh.le,?_,?_⟩ <;> field_simp <;> ring

theorem horizontal_mem {x y z t : ℝ} (hc : Convex ℝ K)
    (ha : ![x,t] ∈ K) (hb : ![y,t] ∈ K) (h : x ≤ z) (h' : z ≤ y) : ![z,t] ∈ K := by
  obtain ⟨u,v,hu,hv,he,hs⟩ := exists_blend h h'
  convert hc ha hb hu hv he using 1
  apply plane_ext
  · exact hs.symm
  · change t = u*t+v*t
    rw [← add_mul, he, one_mul]

theorem leg_mem {l m x y z t : ℝ} (hc : Convex ℝ K) (ha : ![l+m*(x-t), x] ∈ K)
    (hb : ![l+m*(y-t), y] ∈ K) (h : x ≤ z) (h' : z ≤ y) : ![l+m*(z-t),z] ∈ K := by
  obtain ⟨u,v,hu,hv,he,hs⟩ := exists_blend h h'
  convert hc ha hb hu hv he using 1
  apply plane_ext
  · change l + m*(z-t) = u*(l+m*(x-t))+v*(l+m*(y-t))
    linear_combination -(l-m*t)*he - m*hs
  · exact hs.symm

/-- Trapezoid area by the average of two parallel bases. Either may collapse. -/
theorem area_parallel {x y l r u v : ℝ} (h : x < y) (hl : l ≤ r) (hu : u ≤ v) :
    area (quad ![l,x] ![r,x] ![v,y] ![u,y]) = (y-x)*(r-l+(v-u))/2 := by
  rcases hl.eq_or_lt with h₁|h₁
  · subst r
    have ht : quad ![l,x] ![l,x] ![v,y] ![u,y] = triangle ![l,x] ![v,y] ![u,y] := by
      simp [quad, triangle]
    rw [ht, area_triangle, abs_of_nonneg]
    · simp only [turn, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp only [turn, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hu)]
  rcases hu.eq_or_lt with h₂|h₂
  · subst v
    have ht : quad ![l,x] ![r,x] ![u,y] ![u,y] = triangle ![l,x] ![r,x] ![u,y] := by
      simp [quad, triangle]
    rw [ht, area_triangle, abs_of_nonneg]
    · simp only [turn, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp [turn, mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h.le)]
  have hp := mul_pos (sub_pos.mpr h) (sub_pos.mpr h₁)
  have hq := mul_pos (sub_pos.mpr h) (sub_pos.mpr h₂)
  rw [area_quad]
  all_goals simp only [turn, Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals linarith

theorem enclose_strip {x y l r u v : ℝ} (h : x < y)
    (hl : l+u*(x-(x+y)/2) ≤ r+v*(x-(x+y)/2))
    (hu : l+u*(y-(x+y)/2) ≤ r+v*(y-(x+y)/2))
    (hs : ∀ p ∈ K, x ≤ p 1 ∧ p 1 ≤ y ∧
      l+u*(p 1-(x+y)/2) ≤ p 0 ∧ p 0 ≤ r+v*(p 1-(x+y)/2)) :
    Enclosed K ((y-x)*(r-l)) := by
  let t := (x+y)/2
  let Q := quad ![l+u*(x-t), x] ![r+v*(x-t), x] ![r+v*(y-t), y] ![l+u*(y-t), y]
  have cv : Convex ℝ Q := convex_convexHull _ _
  obtain ⟨ha,hb,hc,hd⟩ :=
    quad_vertices ![l+u*(x-t), x] ![r+v*(x-t), x] ![r+v*(y-t), y] ![l+u*(y-t), y]
  apply Enclosed.of_quad (K := K) (a := (y-x)*(r-l))
    (show K ⊆ Q from ?_)
  · rw [area_parallel h hl hu]
    ring
  · intro p hp
    obtain ⟨hx,hy,hp₁,hp₂⟩ := hs p hp
    have hm := horizontal_mem cv (leg_mem cv ha hd hx hy) (leg_mem cv hb hc hx hy) hp₁ hp₂
    rwa [vec_eta] at hm

theorem box_enclosure (h : K ⊆ square) : Enclosed K 1 := by
  have he := enclose_strip (K := K) (l := 0) (r := 1) (u := 0) (v := 0)
    (x := 0) (y := 1) zero_lt_one (by norm_num) (by norm_num) (by
      intro p hp
      obtain ⟨hx,hx',hy,hy'⟩ := mem_square.mp (h hp)
      simpa using And.intro hy ⟨hy',hx,hx'⟩)
  simpa using he

end KuperbergQuadrilateral
