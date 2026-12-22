import ANNS.ChapterIII.TangentMetricOrder
set_option autoImplicit false

open Set Filter unitInterval ANNS.AlgebraicTopology
open scoped Topology Classical ComplexConjugate
open ANNS.ChapterIII.ComplexGeometry.TangentIndex

noncomputable section
variable {F g h : ℂ → ℂ} {a : ℂ} {r : ℝ} (m : ℕ)

example (z : ℂ) (hz : z ≠ 0) : (direction z : ℂ) = z / (‖z‖:ℂ) :=
  coe_direction hz

example (hr : 0 < r) (t : I) : dist (around a r t) a = r := around_dist a hr t
example (hr : 0 < r) (t : I) :
    direction (around a r t - a) = circleCover t := direction_small a hr t

example {n k : ℤ} (h₁ : HasIndex F a n) (h₂ : HasIndex F a k) : n = k := h₁.unique h₂

example (u : Circle) (p : I → ℝ) (hp : Continuous p) (he : p 1 = p 0)
    (hz : ∀ t, F (around a r t) ≠ 0)
    (ht : ∀ t, direction (F (around a r t)) =
      (circleCover t)⁻¹ ^ m * (Circle.exp (p t) * u)) : OnCircle F a r (-(m:ℤ)) :=
  of_angle m u p hp he hz ht

example (hg : ∀ᶠ z in 𝓝 a, ContinuousAt g z) (ha : g a ≠ 0) :
    HasIndex (fun z ↦ conj (z-a) ^ m * g z) a (-(m:ℤ)) :=
  of_conjugate_factor hg ha (Eventually.of_forall fun _ ↦ rfl)

example (a : ℂ) :
    HasIndex (fun z ↦ conj (z-a) ^ m) a (-(m:ℤ)) :=
  of_conjugate_factor (g:=fun _ ↦ (1:ℂ)) (Eventually.of_forall fun _ ↦ continuousAt_const)
    one_ne_zero (Eventually.of_forall fun _ ↦ (mul_one _).symm)

example (hf : AnalyticAt ℂ g a) (hm : analyticOrderAt g a = m)
    (hh : ∀ᶠ z in 𝓝 a, ContinuousAt h z) (ha : h a ≠ 0) :
    HasIndex (fun z ↦ (1/2:ℂ) * conj (g z / h z)) a (-(m:ℤ)) :=
  metric_dual_index hf hm hh ha (Eventually.of_forall fun _ ↦ rfl)

example (hh : ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt h z) (ha : h 0 ≠ 0) :
    HasIndex (fun z ↦ (1/2:ℂ) * conj (z ^ m / h z)) 0 (-(m:ℤ)) := by
  have hm : analyticOrderAt ((id : ℂ → ℂ) ^ m) 0 = m := by
    rw [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]
    simp
  exact metric_dual_index (analyticAt_id.pow m) hm hh ha (Eventually.of_forall fun _ ↦ rfl)

end

#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.direction
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.coe_direction
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.direction_mul
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.direction_pow
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.direction_conj
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.direction_scale
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.direction_unit
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.around
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.cover_continuous
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.around_continuous
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.around_one
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.around_dist
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.around_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.OnCircle
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.HasIndex
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.HasIndex.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.of_lift
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.of_angle
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.argument_factor
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.around_eventually
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.direction_small
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.factor_on_circle
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.of_conjugate_factor
#print axioms ANNS.ChapterIII.ComplexGeometry.TangentIndex.metric_dual_index
