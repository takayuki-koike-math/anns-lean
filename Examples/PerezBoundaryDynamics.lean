import ANNSUedaBridge.PerezOnlyPeriodic
import ANNSUedaBridge.PerezDenseBoundary

open Set Function MeasureTheory
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Perez

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K : Set ℂ} {θ : ℝ}
    {p : Circle → frontier K}

-- Start with any of the compacta obtained in the proof of III.3.18.
example (seq : DiscLimit f U θ K) (hu : Admissible f U)
    (hk : SiegelCompactum f K) (hv : K ⊆ closure U) (hi : Irrational θ) :
    {x ∈ K | ∃ q : ℕ, 0 < q ∧ IsPeriodicPt f q x} = {0} :=
  proposition_3_27 seq hu hk hv hi

-- Use an exterior chart and its boundary values as in III.3.29.
example (seq : DiscLimit f U θ K) (hu : Admissible f U)
    (hk : SiegelCompactum f K) (hv : K ⊆ closure U) (hi : Irrational θ)
    (hh : ExteriorHolomorphic K h) (hp : BoundaryValues h normalizedLength p) :
    Dense (denseOrbits hk.boundary) ∧ IsGδ (denseOrbits hk.boundary) ∧
      harmonicMeasure normalizedLength p (denseOrbits hk.boundary) = 1 :=
  theorem_3_30 seq hu hk hv hi hh hp

-- Starting just with f, U and the multiplier, get both results on the same K.
example (hu : Admissible f U) (hd : deriv f 0 = multiplier θ)
    (hi : Irrational θ) :
    ∃ (K : Set ℂ) (hk : SiegelCompactum f K), K ⊆ closure U ∧
      (K ∩ frontier U).Nonempty ∧
      {x ∈ K | ∃ q : ℕ, 0 < q ∧ IsPeriodicPt f q x} = {0} ∧
      Dense (denseOrbits hk.boundary) ∧ IsGδ (denseOrbits hk.boundary) ∧
      ∃ (h : OpenPartialHomeomorph ℂ ℂ) (p : Circle → frontier K),
        ExteriorHolomorphic K h ∧ BoundaryValues h normalizedLength p ∧
        IsProbabilityMeasure (harmonicMeasure normalizedLength p) ∧
        harmonicMeasure normalizedLength p (denseOrbits hk.boundary) = 1 := by
  obtain ⟨K,hk,hv,hb,seq,rest⟩ := dense_compactum hu hd hi
  exact ⟨K,hk,hv,hb,proposition_3_27 seq hu hk hv hi,rest⟩

#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.Outer.count
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.singleton_of_sum
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.Outer.unique
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.factor_winding
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.argument_principle
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.finite_order
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.delta
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.delta_analytic
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.Outer.finite
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.region
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.inside
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.retract_maps
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.retract_continuous
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.inside_subset
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.ring_contour
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.region_log
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.unit_zero
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.small_region
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.capRadius
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.cap_eq
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.cap_continuous
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.cap_norm
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.cap_outside
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.retract
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.retract_on
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.retract_levels
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.near_K
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.retract_near
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.centered_winding
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.ringPath
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.ring_continuous
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.ring_loop
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.ring_norm
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.ring_outside
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.ring_winding
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.contour_winding
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.left_zero
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.displacement
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.re_lt_one
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.remove_product
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.remove_zero
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.free_iterates
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.circle_iterate
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.circle_analytic
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.circle_side
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.thin
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.side_near
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.Step
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.one_step
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.iterated
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.Outer
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.outer_iterate
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.Outer.moved
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.Outer.image_moved
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.multiplicity_pos
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.finite_zeros
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.Zeros
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.zeros_exist
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.factor_on
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.unit_open
#print axioms ANNS.ChapterIII.Dynamics.Perez.periodic_of_external_rotation
#print axioms ANNS.ChapterIII.Dynamics.Perez.periodic_set_of_external_rotation
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.iterate_regular
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.iterate_zero
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.fixed_multiplicity
#print axioms ANNS.ChapterIII.Dynamics.Perez.periodic_of_266
#print axioms ANNS.ChapterIII.Dynamics.Perez.periodic_set_of_266
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.Outer.winding
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.iterate_winding
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.clip
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.clip_mem
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.clip_zero
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.clip_one
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.scale_continuous
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.scale_ne
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.scaleAt
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.scaleAt_zero
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.reciprocal_mem
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.exterior_ratio
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.scaleAt_eq
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.scaleAt_one
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.secant_winding
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.image_turns
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.transport
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.turns_zero
#print axioms ANNS.ChapterIII.Dynamics.Perez.Periodic.turns_pow
#print axioms ANNS.ChapterIII.Dynamics.Perez.exterior_semiconj
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExternalAngle.in_chart
#print axioms ANNS.ChapterIII.Dynamics.Perez.comparison_266
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExternalAngle.rotation_of_266
#print axioms ANNS.ChapterIII.Dynamics.Perez.compactum_with_disc_limit
#print axioms ANNS.ChapterIII.Dynamics.Perez.compactum_with_external_angle
#print axioms ANNS.ChapterIII.Dynamics.Perez.theorem_3_30
#print axioms ANNS.ChapterIII.Dynamics.Perez.dense_compactum
#print axioms ANNS.ChapterIII.Dynamics.Perez.DiscLimit
#print axioms ANNS.ChapterIII.Dynamics.Perez.DiscLimit.external_angle
#print axioms ANNS.ChapterIII.Dynamics.Perez.dense_orbits_of_disc_limit
#print axioms ANNS.ChapterIII.Dynamics.Perez.proposition_3_27
#print axioms ANNS.ChapterIII.Dynamics.Perez.disc_limit_periodic
#print axioms ANNS.ChapterIII.Dynamics.Perez.periodic_of_disc_limit
#print axioms ANNS.ChapterIII.Dynamics.Perez.periodic_set_of_disc_limit
