module

public import KuperbergQuadrilateral.Solution

@[expose] public section

/-! A concrete instance of all three hypotheses in the Euclidean plane. -/

open MeasureTheory Set
noncomputable section
namespace KuperbergQuadrilateral

def unitSquare : Set EPlane := coordinates.symm '' square

theorem mem_unitSquare (p : EPlane) :
    p ∈ unitSquare ↔ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
  change p ∈ coordinates.symm '' square ↔
    0 ≤ coordinates p 0 ∧ coordinates p 0 ≤ 1 ∧ 0 ≤ coordinates p 1 ∧ coordinates p 1 ≤ 1
  rw [← mem_square]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rwa [coordinates.apply_symm_apply]
  · intro hp
    exact ⟨_,hp,coordinates.symm_apply_apply _⟩

theorem unitSquare_hypotheses :
    Convex ℝ unitSquare ∧ IsCompact unitSquare ∧ (interior unitSquare).Nonempty := by
  refine ⟨body_square.cv.linear_image coordinates.symm.toLinearMap,
    body_square.cp.image coordinates.symm.continuous,?_⟩
  change (interior (coordinates.symm.toHomeomorph '' square)).Nonempty
  rw [← coordinates.symm.toHomeomorph.image_interior]
  apply Nonempty.image
  refine ⟨![1/2,1/2],mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨1/2,by norm_num,?_⟩)⟩
  intro p hp
  have hs := (dist_pi_lt_iff (by norm_num : (0:ℝ) < 1/2)).mp (Metric.mem_ball.mp hp)
  have hx := hs 0
  have hy := hs 1
  rw [Real.dist_eq,abs_lt] at hx hy
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hx hy
  rw [mem_square]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem unitSquare_volume : volume unitSquare = 1 := by
  have hc := unitSquare_hypotheses.2.1
  rw [← volume_coordinates unitSquare hc]
  have he : coordinates '' unitSquare = square := by
    rw [unitSquare,image_image]
    simp
  rw [he,← ENNReal.ofReal_toReal body_square.cp.measure_ne_top]
  change ENNReal.ofReal (area square) = 1
  rw [area_square, ENNReal.ofReal_one]

example : ∃ q : Fin 4 → EPlane, unitSquare ⊆ convexHull ℝ (range q) ∧
    volume (convexHull ℝ (range q)) ≤ ENNReal.ofReal (7/5) := by
  obtain ⟨h,hc,hi⟩ := unitSquare_hypotheses
  simpa only [unitSquare_volume,mul_one] using kuperberg_quadrilateral_bound unitSquare h hc hi

end KuperbergQuadrilateral

#print axioms KuperbergQuadrilateral.kuperberg_quadrilateral_bound
