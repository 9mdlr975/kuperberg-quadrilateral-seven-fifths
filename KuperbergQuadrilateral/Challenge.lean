module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open MeasureTheory

namespace KuperbergQuadrilateral

/--
**Kuperberg Quadrilateral Bound (`7 / 5 = 1.40`):**
Every compact convex body `K ⊆ EuclideanSpace ℝ (Fin 2)` with nonempty interior is contained
in the convex hull of at most four points (a quadrilateral, allowing degeneracy) of area at most
`(7 / 5) * volume K`.
-/
theorem kuperberg_quadrilateral_bound
    (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hK : Convex ℝ K)
    (hc : IsCompact K)
    (hi : (interior K).Nonempty) :
    ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      K ⊆ convexHull ℝ (Set.range q) ∧
      volume (convexHull ℝ (Set.range q)) ≤ ENNReal.ofReal (7 / 5) * volume K := by
  sorry

end KuperbergQuadrilateral
