module

public import KuperbergQuadrilateral.MidpointHull
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# A seven-fifths quadrilateral enclosure

We first test the square and the two axial trapezoids. Only if all three
fail do we construct the four translated frame sides. The remaining case
falls within the certified area budget for the midpoint hull.
-/

open MeasureTheory

namespace KuperbergQuadrilateral

theorem normalized_bound {K : Set Plane} {a b : ℝ} (h : Frame K a b)
    (ha : a ≤ 1/2) (hb : b ≤ 1/2) : Bound K := by
  rcases le_or_gt 1 (7/5*area K) with h₁|h₁
  · exact ⟨_,box_enclosure h.box,h₁⟩
  rcases le_or_gt (T_x K) (7/5*area K) with hx|hx
  · exact ⟨_,h.enclose_x,hx⟩
  rcases le_or_gt (T_y K) (7/5*area K) with hy|hy
  · exact ⟨_,h.enclose_y,hy⟩
  obtain ⟨ha',hb'⟩ := h.heights ha hb h₁ hx hy
  obtain ⟨Q,hQ,hq⟩ := h.side_enclosure (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_or_gt Q (7/5*area K) with ht|ht
  · exact ⟨_,hQ,ht⟩
  have hk := (Cert.bad_regime_interval (by linarith [h.area_half]) h₁ ht hq).1
  have hu := h.budget ha hb h₁ hx hy hk
  obtain ⟨t,hencl,hsmall⟩ := h.midBody.six_small hu.hull.le
  exact ⟨t,hencl.mono (subset_midpointHull K),by linarith only [hsmall,hk]⟩

/-- Every planar convex body has a quadrilateral enclosure of area at most
seven fifths of its area. The four points need not be distinct. -/
theorem kuperberg_quadrilateral_bound
    (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hK : Convex ℝ K)
    (hc : IsCompact K)
    (hi : (interior K).Nonempty) :
    ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      K ⊆ convexHull ℝ (Set.range q) ∧
      volume (convexHull ℝ (Set.range q)) ≤ ENNReal.ofReal (7 / 5) * volume K :=
  reduce_euclidean normalized_bound K hK hc hi

theorem seven_fifths_lt_141 : (7 : ℝ) / 5 < 141 / 100 := by norm_num

theorem seven_fifths_lt_sqrt_two :
    (7 : ℝ) / 5 < (1 - 26 / 10^8) * Real.sqrt 2 := by
  have hh : (141 : ℝ)/100 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

end KuperbergQuadrilateral
