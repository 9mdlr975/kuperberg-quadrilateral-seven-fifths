module

public import KuperbergQuadrilateral.Normalization

@[expose] public section

/-!
# Supporting lines at the middle chord

In strip coordinates the support levels are `x < y` and the horizontal
middle chord is `[l,r]`. A supremum of secant slopes supplies each leg of
a containing trapezoid. This construction also covers a collapsed base.
-/

open Set MeasureTheory
noncomputable section
namespace KuperbergQuadrilateral

variable {K S : Set Plane} {x y l r s a b : ℝ}

/-- The two support levels are attained. -/
structure Strip (K : Set Plane) (x y : ℝ) : Prop extends Body K where
  lt : x < y
  low : ∃ p ∈ K, p 1 = x
  high : ∃ p ∈ K, p 1 = y
  band : ∀ p ∈ K, x ≤ p 1 ∧ p 1 ≤ y

/-- The two endpoints are attained extrema on the middle line. -/
structure Chord (K : Set Plane) (x y l r : ℝ) : Prop extends Strip K x y where
  left : ![l,(x+y)/2] ∈ K
  right : ![r,(x+y)/2] ∈ K
  ends : ∀ p ∈ K, p 1 = (x+y)/2 → l ≤ p 0 ∧ p 0 ≤ r

theorem Chord.order (h : Chord K x y l r) : l ≤ r :=
  (h.ends _ h.left rfl).2

theorem Strip.chord (h : Strip K x y) : ∃ l r, Chord K x y l r := by
  obtain ⟨p,hp,hpx⟩ := h.low
  obtain ⟨q,hq,hqy⟩ := h.high
  let mid := (x+y)/2
  let L := K ∩ {z | z 1 = mid}
  have hc : IsCompact L := h.cp.inter_right (isClosed_eq (continuous_apply 1) continuous_const)
  have hn : L.Nonempty := by
    refine ⟨_, h.cv hp hq (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num), ?_⟩
    simp only [mem_ofPred_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hpx,hqy,mid]
    ring
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hn (continuous_apply 0).continuousOn
  obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn hn (continuous_apply 0).continuousOn
  refine ⟨a 0,b 0,h,?_,?_,fun z hz he ↦ ⟨hmin (a := z) ⟨hz,he⟩,hmax (a := z) ⟨hz,he⟩⟩⟩
  · rw [show ![a 0,(x+y)/2] = a from plane_ext rfl (show a 1 = mid from ha.2).symm]
    exact ha.1
  · rw [show ![b 0,(x+y)/2] = b from plane_ext rfl (show b 1 = mid from hb.2).symm]
    exact hb.1

/-- All lower secants lie below all upper secants. The sign `d` allows the
same proof to construct either supporting line. -/
theorem Strip.slope (h : Strip K x y) (d z : ℝ)
    (hm : ∀ p ∈ K, p 1 = (x+y)/2 → 0 ≤ d*(p 0-z)) :
    ∃ u : ℝ, ∀ p ∈ K, u*(p 1-(x+y)/2) ≤ d*(p 0-z) := by
  let t := (x+y)/2
  let f := fun p : Plane ↦ d*(p 0-z)/(p 1-t)
  let L := f '' (K ∩ {p | p 1 < t})
  have ht := h.lt
  have hn : L.Nonempty := by
    obtain ⟨p,hp,he⟩ := h.low
    exact ⟨f p,p,⟨hp,show p 1 < t by unfold t; linarith⟩,rfl⟩
  have hub (q : Plane) (hq : q ∈ K) (hq' : t < q 1) : f q ∈ upperBounds L := by
    rintro _ ⟨p,⟨hp,hp'⟩,rfl⟩
    change p 1 < t at hp'
    have hv := sub_pos.mpr (hp'.trans hq')
    let a := (q 1-t)/(q 1-p 1)
    let b := (t-p 1)/(q 1-p 1)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hq'.le) hv.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hp'.le) hv.le
    have hs : a+b = 1 := by unfold a b; field_simp; ring
    have hi := hm _ (h.cv hp hq ha hb hs) (by
      change a*p 1 + b*q 1 = t
      unfold a b
      field_simp
      ring)
    change 0 ≤ d*(a*p 0+b*q 0-z) at hi
    have he := mul_nonneg hv.le hi
    unfold a b at he
    field_simp at he
    unfold f
    rw [div_le_iff_of_neg (sub_neg.mpr hp'), div_mul_eq_mul_div,
      div_le_iff₀ (sub_pos.mpr hq')]
    linarith
  have hb : BddAbove L := by
    obtain ⟨q,hq,he⟩ := h.high
    exact ⟨_,hub q hq (by unfold t; linarith)⟩
  refine ⟨sSup L, ?_⟩
  intro p hp
  change sSup L * (p 1-t) ≤ _
  rcases lt_trichotomy (p 1) t with h'|h'|h'
  · exact (div_le_iff_of_neg (sub_neg.mpr h')).mp (le_csSup hb ⟨p,⟨hp,h'⟩,rfl⟩)
  · simpa only [h',sub_self,mul_zero] using hm p hp h'
  · exact (le_div_iff₀ (sub_pos.mpr h')).mp (csSup_le hn (hub p hp h'))

theorem Chord.supports (h : Chord K x y l r) :
    ∃ u v : ℝ, ∀ p ∈ K,
      l+u*(p 1-(x+y)/2) ≤ p 0 ∧ p 0 ≤ r+v*(p 1-(x+y)/2) := by
  obtain ⟨u,hu⟩ := h.toStrip.slope 1 l (fun p hp he ↦ by linarith [(h.ends p hp he).1])
  obtain ⟨v,hv⟩ := h.toStrip.slope (-1) r (fun p hp he ↦ by linarith [(h.ends p hp he).2])
  exact ⟨u,-v,fun p hp ↦ ⟨by linarith [hu p hp], by linarith [hv p hp]⟩⟩

theorem Chord.enclose (h : Chord K x y l r) : Enclosed K ((y-x)*(r-l)) := by
  obtain ⟨u,v,hs⟩ := h.supports
  apply enclose_strip (l := l) (r := r) (u := u) (v := v) h.lt
  · obtain ⟨p,hp,he⟩ := h.low
    simpa only [he] using (hs p hp).1.trans (hs p hp).2
  · obtain ⟨p,hp,he⟩ := h.high
    simpa only [he] using (hs p hp).1.trans (hs p hp).2
  · exact fun p hp ↦ ⟨(h.band p hp).1,(h.band p hp).2,hs p hp⟩

/-- Monotonicity follows by integrating an affine width over the two
omitted intervals. The identity below writes both integrals explicitly. -/
theorem Chord.mono {x' y' l' r' : ℝ} (h : Chord K x y l r)
    (h' : Chord S x' y' l' r') (hs : K ⊆ S) : (y-x)*(r-l) ≤ (y'-x')*(r'-l') := by
  obtain ⟨u,v,hu⟩ := h'.supports
  let w := fun z : ℝ ↦ r'+v*(z-(x'+y')/2) - (l'+u*(z-(x'+y')/2))
  have hw (p : Plane) (hp : p ∈ S) : 0 ≤ w (p 1) :=
    sub_nonneg.mpr ((hu p hp).1.trans (hu p hp).2)
  obtain ⟨p,hp,hpx⟩ := h.low
  obtain ⟨q,hq,hqy⟩ := h.high
  obtain ⟨p',hp',hpx'⟩ := h'.low
  obtain ⟨q',hq',hqy'⟩ := h'.high
  have hlo : x' ≤ x := hpx ▸ (h'.band p (hs hp)).1
  have hhi : y ≤ y' := hqy ▸ (h'.band q (hs hq)).2
  have ha : 0 ≤ w x' + w x := add_nonneg (hpx' ▸ hw p' hp') (hpx ▸ hw p (hs hp))
  have hb : 0 ≤ w y + w y' := add_nonneg (hqy ▸ hw q (hs hq)) (hqy' ▸ hw q' hq')
  have hm : r-l ≤ w ((x+y)/2) := sub_le_sub (hu _ (hs h.right)).2 (hu _ (hs h.left)).1
  have h₁ := mul_nonneg (sub_nonneg.mpr hlo) ha
  have h₂ := mul_nonneg (sub_nonneg.mpr hhi) hb
  have h₃ := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.lt.le)
  unfold w at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

/-! ## Arbitrary nonzero normals -/

/-- In these coordinates the second coordinate is the requested normal
functional. The first is the horizontal coordinate unless the bases are
vertical. The area formula divides by the corresponding absolute determinant. -/
def chart (r s : ℝ) : Plane →ᵃ[ℝ] Plane :=
  if s = 0 then coord 0 1 r s 0 0 else coord 1 0 r s 0 0

@[simp] theorem chart_level (r s : ℝ) (p : Plane) : chart r s p 1 = level r s p := by
  unfold chart
  split <;> simp [level]

theorem chart_det (h : r ≠ 0 ∨ s ≠ 0) : (chart r s).linear.det ≠ 0 := by
  unfold chart
  split
  · rename_i hs
    simp [h.resolve_right (not_not.mpr hs)]
  · rename_i hs
    simp [hs]

theorem Body.strip_of_pos (h : Body K) (hk : 0 < area K) : ∃ x y, Strip K x y := by
  have hn : K.Nonempty := by
    by_contra! he
    simp [he,area] at hk
  obtain ⟨p,hp,hmin⟩ := h.cp.exists_isMinOn hn (continuous_apply 1).continuousOn
  obtain ⟨q,hq,hmax⟩ := h.cp.exists_isMaxOn hn (continuous_apply 1).continuousOn
  have hle (z : Plane) (hz : z ∈ K) : p 1 ≤ z 1 ∧ z 1 ≤ q 1 := ⟨hmin hz,hmax hz⟩
  refine ⟨p 1,q 1,h,?_,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,hle⟩
  by_contra! he
  have hh : K ⊆ {z | level 0 1 z = p 1} := by
    intro z hz
    simpa [level] using le_antisymm ((hle z hz).2.trans he) (hle z hz).1
  have hz := measure_mono_null hh (level_null (Or.inr one_ne_zero) _)
  simp [area,measureReal_def,hz] at hk

theorem Body.chord_in_chart (h : Body K) (hk : 0 < area K) (hn : r ≠ 0 ∨ s ≠ 0) :
    ∃ x y l u, Chord (chart r s '' K) x y l u := by
  have ha : 0 < area (chart r s '' K) := by
    rw [area_affine]
    exact mul_pos (abs_pos.mpr (chart_det hn)) hk
  obtain ⟨x,y,hxy⟩ := (h.image _).strip_of_pos ha
  exact ⟨x,y,hxy.chord⟩

/-- Height times middle width in area-preserving units. The set of possible
values is a singleton whenever the body has positive area and the normal is nonzero. -/
def T_mid (K : Set Plane) (r s : ℝ) : ℝ :=
  sSup {t | ∃ x y l u, Chord (chart r s '' K) x y l u ∧
    (y-x)*(u-l) / |(chart r s).linear.det| = t}

theorem T_mid_eq {u : ℝ} (h : Chord (chart r s '' K) x y l u) :
    T_mid K r s = (y-x)*(u-l) / |(chart r s).linear.det| := by
  unfold T_mid
  refine Eq.trans (congrArg sSup (eq_singleton_iff_unique_mem.mpr ?_)) (sSup_singleton)
  refine ⟨⟨x,y,l,u,h,rfl⟩,?_⟩
  rintro _ ⟨x',y',l',u',h',rfl⟩
  rw [le_antisymm (h'.mono h Subset.rfl) (h.mono h' Subset.rfl)]

theorem Body.enclose_mid (h : Body K) (hk : 0 < area K) (hn : r ≠ 0 ∨ s ≠ 0) :
    Enclosed K (T_mid K r s) := by
  obtain ⟨_,_,_,_,hc⟩ := h.chord_in_chart hk hn
  rw [T_mid_eq hc]
  exact hc.enclose.pull (chart_det hn)

theorem Body.enclose_normal (h : Body K) (hi : (interior K).Nonempty)
    (hn : r ≠ 0 ∨ s ≠ 0) : Enclosed K (T_mid K r s) := by
  have ht := (isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)
  exact h.enclose_mid (ENNReal.toReal_pos ht.ne' h.cp.measure_ne_top) hn

theorem T_mid_mono (h : Body K) (h' : Body S) (hk : 0 < area K)
    (hs : K ⊆ S) (hn : r ≠ 0 ∨ s ≠ 0) : T_mid K r s ≤ T_mid S r s := by
  obtain ⟨_,_,_,_,hc⟩ := h.chord_in_chart hk hn
  obtain ⟨_,_,_,_,hc'⟩ := h'.chord_in_chart (hk.trans_le (area_mono h'.cp hs)) hn
  rw [T_mid_eq hc, T_mid_eq hc']
  exact div_le_div_of_nonneg_right (hc.mono hc' (image_mono hs)) (abs_nonneg _)

/-! ## The axial candidates and the hexagon lower bound -/

def T_x (K : Set Plane) : ℝ := T_mid K 0 1
def T_y (K : Set Plane) : ℝ := T_mid K 1 0

theorem Frame.axial (h : Frame K a b) : ∃ l r, Chord K 0 1 l r := by
  have hs : Strip K 0 1 := ⟨h.toBody, zero_lt_one, ⟨_,h.bottom,rfl⟩, ⟨_,h.top,rfl⟩,
    fun _ hp ↦ (mem_square.mp (h.box hp)).2.2⟩
  exact hs.chord

theorem Chord.axial_width (h : Chord K 0 1 l r) : T_x K = r-l := by
  have he : (chart 0 1 : Plane → Plane) = fun p ↦ p := by
    funext p
    apply plane_ext <;> norm_num [chart]
  have hs : Chord (chart 0 1 '' K) 0 1 l r := by rwa [he,image_id']
  rw [T_x, T_mid_eq hs]
  norm_num [chart]

theorem T_y_swap (K : Set Plane) : T_y K = T_x (swapXY '' K) := by
  have he : (chart 0 1 : Plane → Plane) = fun p ↦ p := by
    funext p
    apply plane_ext <;> norm_num [chart]
  unfold T_y T_x T_mid
  rw [he, image_id']
  simp [chart, swapXY]

theorem Frame.enclose_x (h : Frame K a b) : Enclosed K (T_x K) :=
  h.toBody.enclose_mid (by linarith [h.area_half]) (Or.inr one_ne_zero)

theorem Frame.enclose_y (h : Frame K a b) : Enclosed K (T_y K) :=
  h.toBody.enclose_mid (by linarith [h.area_half]) (Or.inl one_ne_zero)

/-- Cut first through the frame and then through the middle chord. The three
pieces contain a triangle, a trapezoid and a triangle respectively. -/
theorem hexagon_bound (h : Frame K a b) (ha : a ≤ 1/2) :
    1/4 + (1-a)*T_x K/2 ≤ area K := by
  obtain ⟨l,r,hc⟩ := h.axial
  rw [hc.axial_width]
  have hp := h.a_bounds.1
  have lo := h.toBody.cutLow 0 1 a
  have hi := h.toBody.cutHigh 0 1 a
  have mid := hi.cutLow 0 1 (1/2)
  have top := hi.cutHigh 0 1 (1/2)
  have t₁ := lo.tri (A := ![0,a]) (B := ![b,0]) (C := ![1,a])
    ⟨h.left,by simp [level]⟩ ⟨h.bottom,by simp [level,hp]⟩ ⟨h.right,by simp [level]⟩
  have t₂ := mid.four (A := ![0,a]) (B := ![1,a]) (C := ![r,(0+1)/2]) (D := ![l,(0+1)/2])
    ⟨⟨h.left,by simp [level]⟩,by simpa [level] using ha⟩
    ⟨⟨h.right,by simp [level]⟩,by simpa [level] using ha⟩
    ⟨⟨hc.right,by simpa [level] using ha⟩,by simp [level]⟩
    ⟨⟨hc.left,by simpa [level] using ha⟩,by simp [level]⟩
  have t₃ := top.tri (A := ![l,(0+1)/2]) (B := ![r,(0+1)/2]) (C := ![b,1])
    ⟨⟨hc.left,by simpa [level] using ha⟩,by simp [level]⟩
    ⟨⟨hc.right,by simpa [level] using ha⟩,by simp [level]⟩
    ⟨⟨h.top,by simp [level,h.a_bounds.2]⟩,by norm_num [level]⟩
  simp only [turn,Matrix.cons_val_zero,Matrix.cons_val_one] at t₁ t₂ t₃
  have hcut (u : ℝ) := h.toBody.cut (r := 0) (s := 1) (Or.inr one_ne_zero) u
  linarith only [t₁,t₂,t₃,hcut a,hi.cut (r := 0) (s := 1) (Or.inr one_ne_zero) (1/2)]

theorem hexagon_bound_y (h : Frame K a b) (hb : b ≤ 1/2) :
    1/4 + (1-b)*T_y K/2 ≤ area K := by
  rw [T_y_swap]
  simpa only [area_swapXY] using hexagon_bound h.swap hb

end KuperbergQuadrilateral
