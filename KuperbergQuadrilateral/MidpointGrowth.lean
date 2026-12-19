module

public import KuperbergQuadrilateral.SideQuad

@[expose] public section

/-!
# Cost of inserting the four midpoints

For a missing midpoint, two triangles suffice to cover everything added to
the body. A segment can stop inside such a triangle. If it passes the opposite
edge, the remainder belongs to the original convex set.
-/

open Set MeasureTheory
noncomputable section
namespace KuperbergQuadrilateral

variable {K S : Set Plane} {A B C M Z : Plane} {a b l r : ℝ}

def ML : Plane := ![0,1/2]
def MB : Plane := ![1/2,0]
def MR : Plane := ![1,1/2]
def MT : Plane := ![1/2,1]

def adjoin (K : Set Plane) (M : Plane) := convexHull ℝ (insert M K)

theorem subset_adjoin (K : Set Plane) (M : Plane) : K ⊆ adjoin K M :=
  (subset_insert M K).trans (subset_convexHull _ _)

theorem mem_adjoin (K : Set Plane) (M : Plane) : M ∈ adjoin K M :=
  subset_convexHull _ _ (mem_insert _ _)

theorem adjoin_subset (h : K ⊆ S) (hm : M ∈ S) (hc : Convex ℝ S) :
    adjoin K M ⊆ S :=
  convexHull_min (insert_subset hm h) hc

theorem image_adjoin (f : Plane →ᵃ[ℝ] Plane) (K : Set Plane) (M : Plane) :
    f '' adjoin K M = adjoin (f '' K) (f M) := by
  rw [adjoin,f.image_convexHull,image_insert_eq,adjoin]

theorem mem_adjoin_iff (h : Convex ℝ K) (hn : K.Nonempty) :
    Z ∈ adjoin K M ↔ ∃ p ∈ K, Z ∈ segment ℝ M p := by
  rw [adjoin,convexHull_insert hn,h.convexHull_eq,convexJoin_singleton_left,mem_iUnion₂]
  simp only [exists_prop]

theorem Body.adjoin_body (h : Body K) (hn : K.Nonempty) (M : Plane) : Body (adjoin K M) := by
  refine ⟨convex_convexHull _ _,?_⟩
  let g := fun z : ℝ × Plane ↦ (1-z.1) • M + z.1 • z.2
  have he : adjoin K M = g '' (Icc 0 1 ×ˢ K) := by
    ext p
    rw [mem_adjoin_iff h.cv hn]
    constructor
    · rintro ⟨q,hq,hp⟩
      rw [segment_eq_image] at hp
      obtain ⟨t,ht,rfl⟩ := hp
      exact ⟨(t,q),⟨ht,hq⟩,rfl⟩
    · rintro ⟨⟨t,q⟩,⟨ht,hq⟩,rfl⟩
      exact ⟨q,hq,by rw [segment_eq_image]; exact ⟨t,ht,rfl⟩⟩
  rw [he]
  exact (isCompact_Icc.prod h.cp).image (by unfold g; fun_prop)

theorem Frame.adjoin_frame (h : Frame K a b) (hm : M ∈ square) :
    Frame (adjoin K M) a b :=
  ⟨h.toBody.adjoin_body ⟨_,h.left⟩ M, adjoin_subset h.box hm body_square.cv,
    subset_adjoin _ _ h.left, subset_adjoin _ _ h.bottom, subset_adjoin _ _ h.right,
    subset_adjoin _ _ h.top⟩

theorem vertical_mem {x y z t : ℝ} (hc : Convex ℝ K)
    (ha : ![t,x] ∈ K) (hb : ![t,y] ∈ K) (h : x ≤ z) (h' : z ≤ y) : ![t,z] ∈ K := by
  obtain ⟨u,v,hu,hv,he,hs⟩ := exists_blend h h'
  convert hc ha hb hu hv he using 1
  apply plane_ext
  · change t = u*t+v*t
    rw [← add_mul, he, one_mul]
  · exact hs.symm

/-- Cover a ray by the near triangle and the part behind its far edge. -/
theorem ray_cover (h : Convex ℝ K) (ha : A ∈ K) (hb : B ∈ K) (hc : C ∈ K)
    (ht : 0 < turn M A B) (hl : 0 ≤ turn M A C) (hr : 0 ≤ turn B M C)
    (hz : Z ∈ segment ℝ M C) : Z ∈ K ∨ Z ∈ triangle M A B := by
  rcases le_or_gt 0 (turn A B Z) with h₀|h₀
  · right
    have h₁ : 0 ≤ turn M A Z := (convex_left M A).segment_subset (by simp) hl hz
    have h₂ : 0 ≤ turn B M Z := (convex_left B M).segment_subset (by simp) hr hz
    exact mem_of_turn (body_triangle M A B).cv (subset_convexHull _ _ (by simp))
      (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp)) ht h₁ h₀ h₂
  · left
    have h₁ : 0 < turn B A C := by
      rw [turn_swap,neg_pos]
      by_contra! h'
      exact h₀.not_ge ((convex_left A B).segment_subset
        (show 0 ≤ turn A B M by rw [← turn_cycle]; exact ht.le) h' hz)
    have h₂ : 0 ≤ turn A C M := by rw [← turn_cycle]; exact hl
    have h₃ : 0 ≤ turn C B M := by rw [turn_cycle]; exact hr
    exact mem_of_turn h hb ha hc h₁ (by rw [turn_swap]; linarith)
      ((convex_left A C).segment_subset h₂ (by simp) hz)
      ((convex_left C B).segment_subset h₃ (by simp) hz)

theorem Frame.upper_tangent (h : Frame K a b) (ha : a ≤ 1/2) (hm : ML ∉ K) :
    ∃ Q ∈ K, 1/2 < Q 1 ∧ ∀ p ∈ K, 1/2 ≤ p 1 → 0 ≤ turn Q ML p := by
  let U := K ∩ {p | 1/2 ≤ p 1}
  have hU : IsCompact U := h.cp.inter_right (isClosed_le continuous_const (continuous_apply 1))
  have hx (p : Plane) (hp : p ∈ U) : 0 < p 0 := by
    refine ((mem_square.mp (h.box hp.1)).1).lt_of_ne ?_
    intro hz
    have he : ![0,p 1] = p := plane_ext hz rfl
    exact hm (vertical_mem h.cv h.left (he.symm ▸ hp.1 : ![0,p 1] ∈ K) ha hp.2)
  have hd : ![b,1] ∈ U := ⟨h.top, by norm_num⟩
  let f := fun p : Plane ↦ (p 1-1/2)/p 0
  have hf : ContinuousOn f U := by
    exact ((continuous_apply (1 : Fin 2)).sub continuous_const).continuousOn.div
      (continuous_apply 0).continuousOn (fun p hp ↦ (hx p hp).ne')
  obtain ⟨Q,hQ,hmax⟩ := hU.exists_isMaxOn ⟨_,hd⟩ hf
  have hs (p : Plane) (hp : p ∈ U) :
      (p 1-1/2)*Q 0 ≤ (Q 1-1/2)*p 0 :=
    (div_le_div_iff₀ (hx p hp) (hx Q hQ)).mp (hmax hp)
  refine ⟨Q,hQ.1,?_,?_⟩
  · have he := hs _ hd
    have ht : 0 < ![b,(1:ℝ)] 0 := hx _ hd
    apply lt_of_sub_pos
    exact pos_of_mul_pos_left ((mul_pos (by norm_num : (0:ℝ) < ![b,(1:ℝ)] 1-1/2)
      (hx Q hQ)).trans_le he) ht.le
  · intro p hp hy
    simp only [turn,ML,Matrix.cons_val_zero,Matrix.cons_val_one]
    linarith only [hs p ⟨hp,hy⟩]

theorem Frame.add_left (h : Frame K a b) (ha : a ≤ 1/2) (hp : ![l,1/2] ∈ K) :
    area (adjoin K ML) ≤ area K + (1-a)*l/2 := by
  have hl : 0 ≤ l := (mem_square.mp (h.box hp)).1
  by_cases hm : ML ∈ K
  · have he := area_mono h.cp (adjoin_subset Subset.rfl hm h.cv)
    exact he.trans (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (sub_nonneg.mpr h.a_bounds.2) hl) (by norm_num)))
  have hl' : 0 < l := hl.lt_of_ne (by rintro rfl; exact hm hp)
  have ha' : a < 1/2 := ha.lt_of_ne (by intro he; apply hm; unfold ML; rw [← he]; exact h.left)
  obtain ⟨Q,hQ,hy,hcone⟩ := h.upper_tangent ha hm
  have t₁ : 0 < turn ML ![0,a] ![l,1/2] := by
    simp only [turn,ML,Matrix.cons_val_zero,Matrix.cons_val_one]
    linarith only [mul_pos (sub_pos.mpr ha') hl']
  have t₂ : 0 < turn ML ![l,1/2] Q := by
    simp only [turn,ML,Matrix.cons_val_zero,Matrix.cons_val_one]
    linarith only [mul_pos hl' (sub_pos.mpr hy)]
  have hsub : adjoin K ML ⊆ K ∪ triangle ML ![0,a] ![l,1/2] ∪ triangle ML ![l,1/2] Q := by
    intro z hz
    obtain ⟨p,hp',hs⟩ := (mem_adjoin_iff h.cv ⟨_,h.left⟩).mp hz
    rcases le_total (p 1) (1/2) with h₁|h₁
    · left
      apply ray_cover h.cv h.left hp hp' t₁ _ _ hs
      · simp only [turn,ML,Matrix.cons_val_zero,Matrix.cons_val_one]
        linarith only [mul_nonneg (sub_nonneg.mpr ha) (mem_square.mp (h.box hp')).1]
      · simp only [turn,ML,Matrix.cons_val_zero,Matrix.cons_val_one]
        linarith only [mul_nonneg hl (sub_nonneg.mpr h₁)]
    · have h₂ : 0 ≤ turn ML ![l,1/2] p := by
        simp only [turn,ML,Matrix.cons_val_zero,Matrix.cons_val_one]
        linarith only [mul_nonneg hl (sub_nonneg.mpr h₁)]
      exact (ray_cover h.cv hp hQ hp' t₂ h₂ (hcone p hp' h₁) hs).imp_left (mem_union_left _)
  apply (area_mono ((h.cp.union (body_triangle _ _ _).cp).union (body_triangle _ _ _).cp) hsub).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add_left (measureReal_union_le _ _) _).trans
  change area K + area (triangle ML ![0,a] ![l,1/2]) + area (triangle ML ![l,1/2] Q) ≤ _
  rw [area_triangle, area_triangle, abs_of_pos t₁, abs_of_pos t₂]
  simp only [turn,ML,Matrix.cons_val_zero,Matrix.cons_val_one]
  linarith only [mul_nonneg hl (sub_nonneg.mpr (mem_square.mp (h.box hQ)).2.2.2)]

theorem Frame.add_right (h : Frame K a b) (ha : a ≤ 1/2) (hp : ![r,1/2] ∈ K) :
    area (adjoin K MR) ≤ area K + (1-a)*(1-r)/2 := by
  have hp' : ![1-r,1/2] ∈ flipX '' K := ⟨_,hp,by simp⟩
  have he := h.reflectX.add_left ha hp'
  have hm : flipX MR = ML := by simp [MR,ML]
  rw [← area_flipX (adjoin K MR),image_adjoin,hm]
  rwa [area_flipX K] at he

theorem ML_box : ML ∈ square := by norm_num [ML]
theorem MR_box : MR ∈ square := by norm_num [MR]
theorem MB_box : MB ∈ square := by norm_num [MB]
theorem MT_box : MT ∈ square := by norm_num [MT]

def horizontalHull (K : Set Plane) := adjoin (adjoin K ML) MR

theorem Frame.horizontal (h : Frame K a b) : Frame (horizontalHull K) a b :=
  (h.adjoin_frame ML_box).adjoin_frame MR_box

theorem subset_horizontal (K : Set Plane) : K ⊆ horizontalHull K :=
  (subset_adjoin _ _).trans (subset_adjoin _ _)

/-- Both original endpoints are still available at the second insertion. -/
theorem Frame.horizontal_area (h : Frame K a b) (ha : a ≤ 1/2) :
    area (horizontalHull K) ≤ area K + (1-a)*(1-T_x K)/2 := by
  obtain ⟨l,r,hc⟩ := h.axial
  rw [hc.axial_width, horizontalHull]
  have hl : ![l,1/2] ∈ K := by simpa using hc.left
  have hr : ![r,1/2] ∈ K := by simpa using hc.right
  linarith only [h.add_left ha hl, (h.adjoin_frame ML_box).add_right ha (subset_adjoin K ML hr)]

theorem Frame.vertical_area (h : Frame K a b) (hb : b ≤ 1/2) :
    area (adjoin (adjoin K MB) MT) ≤ area K + (1-b)*(1-T_y K)/2 := by
  have ht : swapXY MT = MR := by simp [MT,MR]
  have hl : swapXY MB = ML := by simp [MB,ML]
  rw [← area_swapXY (adjoin _ _), image_adjoin, image_adjoin, ht, hl,T_y_swap]
  have he := h.swap.horizontal_area hb
  rwa [area_swapXY K] at he

def midpointHull (K : Set Plane) := convexHull ℝ (K ∪ {ML,MB,MR,MT})

theorem subset_midpointHull (K : Set Plane) : K ⊆ midpointHull K :=
  subset_union_left.trans (subset_convexHull _ _)

theorem midpointHull_eq (K : Set Plane) :
    midpointHull K = adjoin (adjoin (horizontalHull K) MB) MT := by
  apply Subset.antisymm
  · refine convexHull_min (union_subset ?_ ?_) (convex_convexHull _ _)
    · exact (subset_horizontal K).trans ((subset_adjoin _ _).trans (subset_adjoin _ _))
    · rw [insert_subset_iff,insert_subset_iff,insert_subset_iff,singleton_subset_iff]
      exact ⟨subset_adjoin _ _ (subset_adjoin _ _ (subset_adjoin _ _ (mem_adjoin K ML))),
        subset_adjoin _ _ (mem_adjoin _ _),
        subset_adjoin _ _ (subset_adjoin _ _ (mem_adjoin _ _)),mem_adjoin _ _⟩
  · have cv : Convex ℝ (midpointHull K) := convex_convexHull _ _
    have hh : {ML,MB,MR,MT} ⊆ midpointHull K :=
      subset_union_right.trans (subset_convexHull _ _)
    rw [insert_subset_iff,insert_subset_iff,insert_subset_iff,singleton_subset_iff] at hh
    exact adjoin_subset (adjoin_subset (adjoin_subset
      (adjoin_subset (subset_midpointHull K) hh.1 cv) hh.2.2.1 cv) hh.2.1 cv) hh.2.2.2 cv

theorem Frame.midpoint (h : Frame K a b) : Frame (midpointHull K) a b := by
  rw [midpointHull_eq]
  exact (h.horizontal.adjoin_frame MB_box).adjoin_frame MT_box

theorem Frame.midpoint_area (h : Frame K a b) (ha : a ≤ 1/2) (hb : b ≤ 1/2) :
    area (midpointHull K) ≤ area K + (1-a)*(1-T_x K)/2 + (1-b)*(1-T_y K)/2 := by
  have hm : T_y K ≤ T_y (horizontalHull K) :=
    T_mid_mono h.toBody h.horizontal.toBody (by linarith [h.area_half]) (subset_horizontal K)
      (Or.inl one_ne_zero)
  rw [midpointHull_eq]
  linarith only [h.horizontal_area ha,h.horizontal.vertical_area hb,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.b_bounds.2)]

/-- From here on, only the box and its four side midpoints are required. -/
structure MidBody (K : Set Plane) : Prop extends Body K where
  box : K ⊆ square
  left : ML ∈ K
  bottom : MB ∈ K
  right : MR ∈ K
  top : MT ∈ K

theorem Frame.midBody (h : Frame K a b) : MidBody (midpointHull K) := by
  refine ⟨h.midpoint.toBody,h.midpoint.box,?_,?_,?_,?_⟩ <;>
    exact subset_convexHull _ _ (Or.inr (by simp))

theorem MidBody.reflectX (h : MidBody K) : MidBody (flipX '' K) := by
  refine ⟨h.toBody.image _,flipX_box h.box,⟨_,h.right,?_⟩,⟨_,h.bottom,?_⟩,
    ⟨_,h.left,?_⟩,⟨_,h.top,?_⟩⟩ <;> norm_num [ML,MB,MR,MT]

theorem MidBody.reflectY (h : MidBody K) : MidBody (flipY '' K) := by
  refine ⟨h.toBody.image _,flipY_box h.box,⟨_,h.left,?_⟩,⟨_,h.top,?_⟩,
    ⟨_,h.right,?_⟩,⟨_,h.bottom,?_⟩⟩ <;> norm_num [ML,MB,MR,MT]

theorem MidBody.reflectXY (h : MidBody K) : MidBody (opposite '' K) := by
  rw [opposite_image]
  exact h.reflectX.reflectY

theorem MidBody.swap (h : MidBody K) : MidBody (swapXY '' K) := by
  refine ⟨h.toBody.image _,swapXY_box h.box,⟨_,h.bottom,?_⟩,⟨_,h.left,?_⟩,
    ⟨_,h.top,?_⟩,⟨_,h.right,?_⟩⟩ <;> norm_num [ML,MB,MR,MT]

end KuperbergQuadrilateral
