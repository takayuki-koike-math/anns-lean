import ANNSUedaBridge.ExternalSiegel
open Set Filter Metric Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CircleKAM
open scoped Topology
noncomputable section
section
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}
example (a : PreservesUnitOrientation g) (b : unitRotationNumber a = θ) :
    ∃ V : CircleDeg1Liftˣ, (V:CircleDeg1Lift).translationNumber = θ ∧
      ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x) :=
  lift_at_angle a b
example (a : RotationConjugate V θ)
    (πg : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x))
    (bg : Collar.Extends g G) (hh : Perez.Exterior K h)
    (hk : IsCompact K) (hz : 0 ∈ K) (iv : MapsTo f K K) (b : K ⊆ ball 0 R)
    (p : 1 < r) (eq : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → f (h z) = h (G z)) :
    ∃ δ : ℝ, 0 < δ ∧ Transfer.Confined f δ R :=
  a.confined πg bg hh hk hz iv b p eq
example (p : ExternalFormula f h g) (hh : Perez.Exterior K h)
    (hk : IsCompact K) (hz : 0 ∈ K) (iv : f '' K = K)
    (sk : K ⊆ ball 0 R) (inj : InjOn f (ball 0 R))
    (hf : DifferentiableOn ℂ f (ball 0 R)) (h0 : f 0 = 0) (hu : ‖deriv f 0‖ = 1)
    (c : ∀ z, g (k z) = k (μ * z)) (v : Welding.HolomorphicTrace k) :
    ∃ j, Linearizing f (deriv f 0) j :=
  p.linearizes hh hk hz iv sk inj hf h0 hu k.surjective c v
example (b : ¬ IsBrjuno θ)
    (hh : Perez.Exterior K h) (hk : IsCompact K) (hz : 0 ∈ K)
    (iv : Quadratic.family θ '' K = K) (sk : K ⊆ ball 0 (1/2))
    (p : ExternalFormula (Quadratic.family θ) h g)
    (c : ∀ z, g (k z) = k (μ * z)) :
    ¬ Welding.HolomorphicTrace k :=
  external_no_trace b hh hk hz iv sk p k.surjective c
example (b : ¬ IsBrjuno θ)
    (hh : Perez.Exterior K h) (hk : IsCompact K) (hz : 0 ∈ K)
    (iv : Quadratic.family θ '' K = K) (sk : K ⊆ ball 0 (1/2))
    (p : ExternalFormula (Quadratic.family θ) h g)
    (πg : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) :
    ¬ RotationConjugate V θ :=
  external_no_conjugacy b hh hk hz iv sk p πg
end
end
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.point_map
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.point_add
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.analytic_pair
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.RotationConjugate.extensions
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.outside_param
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.outside_local
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.outside_range
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.orbit_param
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.orbit_preimage
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.orbit_all
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.confinement_of_exterior
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.RotationConjugate.confined
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.RotationConjugate.linearizes
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.RotationConjugate.quadratic
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.trace_open
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.trace_covers
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.circularCore
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.circularCore_mem
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.circularCore_mul
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.circularCore_self
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.invariant_near_rim
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.confined_of_trace
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.ExternalFormula
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.no_reentry
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.ExternalFormula.collars
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.ExternalFormula.linearizes
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.external_no_trace
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.external_no_conjugacy
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.point_add_int
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.lift_at_angle
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.ExternalFormula.of_branch
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.external_no_trace_of_compactum
