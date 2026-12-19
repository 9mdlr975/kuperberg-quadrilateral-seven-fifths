module

public import KuperbergQuadrilateral.PolyArea

@[expose] public section

/-!
# A maximal frame and the unit square

The two diagonals of a maximum-determinant frame become the coordinate
directions. Substitution of a point for each of the four endpoints gives
the four supporting sides of the square. Reflections are performed only
after this step.
-/

open Set MeasureTheory
noncomputable section
namespace KuperbergQuadrilateral

variable {K : Set Plane} {a b : ℝ}

def Bound (K : Set Plane) : Prop := ∃ t, Enclosed K t ∧ t ≤ 7/5 * area K

theorem Bound.pull {f : Plane →ᵃ[ℝ] Plane} (h : Bound (f '' K)) (hd : f.linear.det ≠ 0) :
    Bound K := by
  obtain ⟨t,ht,he⟩ := h
  rw [area_affine] at he
  refine ⟨_, ht.pull hd, (div_le_iff₀ (abs_pos.mpr hd)).mpr ?_⟩
  linarith

def flipX := coord (-1) 0 0 1 1 0
def flipY := coord 1 0 0 (-1) 0 1
def swapXY := coord 0 1 1 0 0 0

@[simp] theorem flipX_apply (p : Plane) : flipX p = ![1-p 0, p 1] := by
  apply plane_ext <;> simp [flipX,sub_eq_add_neg,add_comm]

@[simp] theorem flipY_apply (p : Plane) : flipY p = ![p 0, 1-p 1] := by
  apply plane_ext <;> simp [flipY,sub_eq_add_neg,add_comm]

@[simp] theorem swapXY_apply (p : Plane) : swapXY p = ![p 1,p 0] := by
  apply plane_ext <;> simp [swapXY]

@[simp] theorem det_flipX : flipX.linear.det = -1 := by norm_num [flipX]
@[simp] theorem det_flipY : flipY.linear.det = -1 := by norm_num [flipY]
@[simp] theorem det_swapXY : swapXY.linear.det = -1 := by norm_num [swapXY]

@[simp] theorem area_flipX (K : Set Plane) : area (flipX '' K) = area K := by
  rw [area_affine]; simp

@[simp] theorem area_flipY (K : Set Plane) : area (flipY '' K) = area K := by
  rw [area_affine]; simp

@[simp] theorem area_swapXY (K : Set Plane) : area (swapXY '' K) = area K := by
  rw [area_affine]; simp

theorem flipX_box (h : K ⊆ square) : flipX '' K ⊆ square := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨hx,hx',hy,hy'⟩ := mem_square.mp (h hp)
  rw [flipX_apply,mem_square]
  exact ⟨sub_nonneg.mpr hx', sub_le_self _ hx, hy, hy'⟩

theorem flipY_box (h : K ⊆ square) : flipY '' K ⊆ square := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨hx,hx',hy,hy'⟩ := mem_square.mp (h hp)
  rw [flipY_apply,mem_square]
  exact ⟨hx,hx', sub_nonneg.mpr hy', sub_le_self _ hy⟩

theorem swapXY_box (h : K ⊆ square) : swapXY '' K ⊆ square := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨hx,hx',hy,hy'⟩ := mem_square.mp (h hp)
  rw [swapXY_apply,mem_square]
  exact ⟨hy,hy',hx,hx'⟩

structure Frame (K : Set Plane) (a b : ℝ) : Prop extends Body K where
  box : K ⊆ square
  left : ![0,a] ∈ K
  bottom : ![b,0] ∈ K
  right : ![1,a] ∈ K
  top : ![b,1] ∈ K

theorem Frame.a_bounds (h : Frame K a b) : 0 ≤ a ∧ a ≤ 1 :=
  (mem_square.mp (h.box h.left)).2.2

theorem Frame.b_bounds (h : Frame K a b) : 0 ≤ b ∧ b ≤ 1 :=
  ⟨(mem_square.mp (h.box h.bottom)).1,(mem_square.mp (h.box h.bottom)).2.1⟩

theorem Frame.area_half (h : Frame K a b) : 1/2 ≤ area K := by
  have ht := h.toBody.four h.left h.bottom h.right h.top
  simp only [turn,Matrix.cons_val_zero,Matrix.cons_val_one] at ht
  linarith

theorem Frame.swap (h : Frame K a b) : Frame (swapXY '' K) b a :=
  ⟨h.toBody.image _, swapXY_box h.box, ⟨_,h.bottom,by simp⟩, ⟨_,h.left,by simp⟩,
    ⟨_,h.top,by simp⟩, ⟨_,h.right,by simp⟩⟩

theorem Frame.reflectX (h : Frame K a b) : Frame (flipX '' K) a (1-b) :=
  ⟨h.toBody.image _, flipX_box h.box, ⟨_,h.right,by simp⟩, ⟨_,h.bottom,by simp⟩,
    ⟨_,h.left,by simp⟩, ⟨_,h.top,by simp⟩⟩

theorem Frame.reflectY (h : Frame K a b) : Frame (flipY '' K) (1-a) b :=
  ⟨h.toBody.image _, flipY_box h.box, ⟨_,h.left,by simp⟩, ⟨_,h.top,by simp⟩,
    ⟨_,h.right,by simp⟩, ⟨_,h.bottom,by simp⟩⟩

/-- The determinant of the horizontal and vertical differences, in that order. -/
def frameDet (A B G D : Plane) :=
  (G 0 - A 0)*(D 1 - B 1) - (G 1 - A 1)*(D 0 - B 0)

theorem positive_frame (hi : (interior K).Nonempty) :
    ∃ A ∈ K, ∃ B ∈ K, ∃ G ∈ K, ∃ D ∈ K, 0 < frameDet A B G D := by
  obtain ⟨p,hp⟩ := hi
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨p, interior_subset hp, p, interior_subset hp, ![p 0+r/2,p 1], hball ?_,
    ![p 0,p 1+r/2], hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i <;> simp [abs_of_pos hr] <;> linarith
  · rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i <;> simp [abs_of_pos hr] <;> linarith
  · simp [frameDet]
    positivity

theorem maximal_frame (hc : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ A ∈ K, ∃ B ∈ K, ∃ G ∈ K, ∃ D ∈ K, 0 < frameDet A B G D ∧
      ∀ A' ∈ K, ∀ B' ∈ K, ∀ G' ∈ K, ∀ D' ∈ K, frameDet A' B' G' D' ≤ frameDet A B G D := by
  obtain ⟨p,hp,q,hq,r,hr,s,hs,ht⟩ := positive_frame hi
  let f := fun z : (Plane × Plane) × (Plane × Plane) ↦ frameDet z.1.1 z.1.2 z.2.1 z.2.2
  have hfc : Continuous f := by unfold f frameDet; fun_prop
  obtain ⟨⟨⟨A,B⟩,⟨G,D⟩⟩,⟨⟨ha,hb⟩,hg,hd⟩,hm⟩ :=
    ((hc.prod hc).prod (hc.prod hc)).exists_isMaxOn
      ⟨((p,q),(r,s)),⟨hp,hq⟩,hr,hs⟩ hfc.continuousOn
  exact ⟨A,ha,B,hb,G,hg,D,hd,ht.trans_le (hm (a := ((p,q),(r,s))) ⟨⟨hp,hq⟩,hr,hs⟩),
    fun x hx y hy u hu v hv ↦ hm (a := ((x,y),(u,v))) ⟨⟨hx,hy⟩,hu,hv⟩⟩

def frameMap (A B G D : Plane) : Plane →ᵃ[ℝ] Plane :=
  let M := frameDet A B G D
  coord ((D 1 - B 1)/M) ((B 0 - D 0)/M) ((A 1 - G 1)/M) ((G 0 - A 0)/M)
    ((A 1*(D 0 - B 0)-A 0*(D 1 - B 1))/M)
    ((B 0*(G 1 - A 1)-B 1*(G 0 - A 0))/M)

theorem frameMap_det (A B G D : Plane) (hm : 0 < frameDet A B G D) :
    (frameMap A B G D).linear.det = 1 / frameDet A B G D := by
  simp only [frameMap, det_coord]
  field_simp
  unfold frameDet
  ring

theorem frameMap_x (A B G D P : Plane) :
    frameMap A B G D P 0 = frameDet A B P D / frameDet A B G D := by
  simp only [frameMap, coord_x, frameDet]
  ring

theorem frameMap_y (A B G D P : Plane) :
    frameMap A B G D P 1 = frameDet A B G P / frameDet A B G D := by
  simp only [frameMap, coord_y, frameDet]
  ring

theorem normalized_frame (h : Body K) (hi : (interior K).Nonempty) :
    ∃ (f : Plane →ᵃ[ℝ] Plane) (a b : ℝ), f.linear.det ≠ 0 ∧ Frame (f '' K) a b := by
  obtain ⟨A,ha,B,hb,G,hg,D,hd,hm,hmax⟩ := maximal_frame h.cp hi
  let f := frameMap A B G D
  refine ⟨f, f A 1, f B 0, ?_, h.image f, ?_, ⟨A,ha,?_⟩, ⟨B,hb,?_⟩, ⟨G,hg,?_⟩, ⟨D,hd,?_⟩⟩
  · rw [show f = frameMap A B G D from rfl, frameMap_det _ _ _ _ hm]
    positivity
  · rintro _ ⟨P,hp,rfl⟩
    rw [mem_square, show f = frameMap A B G D from rfl, frameMap_x, frameMap_y]
    refine ⟨div_nonneg ?_ hm.le, (div_le_one hm).mpr (hmax A ha B hb P hp D hd),
      div_nonneg ?_ hm.le, (div_le_one hm).mpr (hmax A ha B hb G hg P hp)⟩
    · have he := hmax P hp B hb G hg D hd
      unfold frameDet at he ⊢
      linarith
    · have he := hmax A ha P hp G hg D hd
      unfold frameDet at he ⊢
      linarith
  · refine plane_ext ?_ rfl
    rw [show f = frameMap A B G D from rfl,frameMap_x]
    simp [frameDet]
  · refine plane_ext rfl ?_
    rw [show f = frameMap A B G D from rfl,frameMap_y]
    simp [frameDet]
  · apply plane_ext
    · exact (frameMap_x _ _ _ _ _).trans (div_self hm.ne')
    · change frameMap A B G D G 1 = frameMap A B G D A 1
      rw [frameMap_y, frameMap_y]
      congr 1
      unfold frameDet
      ring
  · apply plane_ext
    · change frameMap A B G D D 0 = frameMap A B G D B 0
      rw [frameMap_x, frameMap_x]
      congr 1
      unfold frameDet
      ring
    · exact (frameMap_y _ _ _ _ _).trans (div_self hm.ne')

/-- Only the case of a frame in the lower half of each coordinate remains. -/
theorem reduce_frame (solve : ∀ {S : Set Plane} {a b : ℝ}, Frame S a b →
    a ≤ 1/2 → b ≤ 1/2 → Bound S) (h : Body K) (hi : (interior K).Nonempty) : Bound K := by
  have row {S : Set Plane} {a b : ℝ} (hf : Frame S a b) (ha : a ≤ 1/2) : Bound S := by
    rcases le_or_gt b (1/2) with hb|hb
    · exact solve hf ha hb
    · exact (solve hf.reflectX ha (by linarith)).pull (by simp)
  obtain ⟨f,a,b,hd,hf⟩ := normalized_frame h hi
  apply Bound.pull (f := f) _ hd
  rcases le_or_gt a (1/2) with ha|ha
  · exact row hf ha
  · exact (row hf.reflectY (by linarith)).pull (by simp)

/-! ## Transport between the two standard models of the plane -/

abbrev EPlane := EuclideanSpace ℝ (Fin 2)

def coordinates : EPlane ≃L[ℝ] Plane :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)

theorem volume_coordinates (K : Set EPlane) (hc : IsCompact K) :
    volume (coordinates '' K) = volume K := by
  have hm : MeasurePreserving coordinates volume volume := PiLp.volume_preserving_ofLp _
  rw [← hm.measure_preimage (hc.image coordinates.continuous).measurableSet.nullMeasurableSet,
    preimage_image_eq _ coordinates.injective]

theorem reduce_euclidean (solve : ∀ {S : Set Plane} {a b : ℝ}, Frame S a b →
    a ≤ 1/2 → b ≤ 1/2 → Bound S)
    (K : Set EPlane) (hK : Convex ℝ K) (hc : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ q : Fin 4 → EPlane, K ⊆ convexHull ℝ (range q) ∧
      volume (convexHull ℝ (range q)) ≤ ENNReal.ofReal (7/5) * volume K := by
  have h : Body (coordinates '' K) :=
    ⟨hK.linear_image coordinates.toLinearMap, hc.image coordinates.continuous⟩
  have hi' : (interior (coordinates '' K)).Nonempty := by
    change (interior (coordinates.toHomeomorph '' K)).Nonempty
    rw [← coordinates.toHomeomorph.image_interior]
    exact hi.image _
  obtain ⟨t,⟨v,hv,ht⟩,he⟩ := reduce_frame solve h hi'
  let q := coordinates.symm ∘ v
  let Q := convexHull ℝ (range q)
  have hQ : coordinates '' Q = convexHull ℝ (range v) := by
    change coordinates.toLinearMap '' convexHull ℝ (range q) = _
    rw [LinearMap.image_convexHull, ← range_comp]
    have hv' : coordinates.toLinearMap ∘ q = v := by
      ext i : 1
      exact coordinates.apply_symm_apply _
    rw [hv']
  have hcp : IsCompact Q := (finite_range q).isCompact_convexHull ℝ
  rw [← hQ] at hv ht
  refine ⟨q, (image_subset_image_iff coordinates.injective).mp hv, ?_⟩
  rw [← ht,area,area,measureReal_def,measureReal_def,
    volume_coordinates _ hcp, volume_coordinates _ hc] at he
  have hh := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_toReal hcp.measure_ne_top, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7/5),
    ENNReal.ofReal_toReal hc.measure_ne_top] at hh
  exact hh

end KuperbergQuadrilateral
