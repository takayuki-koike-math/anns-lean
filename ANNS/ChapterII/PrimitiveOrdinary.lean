module

public import ANNS.ChapterII.PrimitiveGlobalEdge
public import ANNS.ChapterII.PrimitivePotentials

/-! # ANNS II.3.84. The Čech representative has exactly the ordinary singular period class. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open OrderedCech.TopologicalComparison.DegreeOne
open SmoothSingular Bundle NativeIdentityFlat NativeIdentityCanonical
open scoped ContDiff Manifold Simplicial
attribute [local instance] OrderedCech.has_ext
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {κ : Type} (U : κ → Opens M)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (hU : Good U) (D : SmoothBundle.AdaptedCenters (E := E)
      (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) (hu : iSup U = ⊤)


theorem ordinary_eq_of_potential (a : ScalarForm E U) (c : ComplexCycles M)
    (w : M → ℂ) (h : ∀ (σ : Simplex E M 1) (i : κ), (∀ x, σ.val x ∈ U i) →
      periodEdge E U D hu a σ - c.val (ordinary σ) = w (vertex E σ 0) - w (vertex E σ 1)) :
    ordinaryPeriodCohomology D 1 (toGlobal E U D hu 1 (ScalarClass E U a)) = complexClass c := by
  obtain ⟨z,hz,hz'⟩ := global_edge E U D hu a
  have he := small_class_eq E U hu z (pullCycle (subcomplex E M).ι c) w (by
    intro σ i hi
    rw [hz']
    exact h σ i hi)
  apply (ordinarySmoothEquiv E M 1).injective
  rw [ordinaryPeriod_restriction,← hz,he]
  unfold ordinarySmoothEquiv complexClass
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem example_3_84_singular_rep (a : ScalarForm E U) (b : A (GX M ℂ) U 1)
    (hb : d (GX M ℂ) U 1 b = 0)
    (he : example_3_84 E U hU (ScalarClass E U a) = cl b hb) :
    ordinaryPeriodCohomology D 1 (toGlobal E U D hu 1 (ScalarClass E U a)) =
      proposition_3_81_good hu hU ℂ 1 (cl b hb) := by
  obtain ⟨c,hc⟩ := exists_complex (proposition_3_81_good hu hU ℂ 1 (cl b hb))
  obtain ⟨w,hw⟩ := small_potential E U hU D hu a b hb he c
    (by rw [hc,proposition_3_81_good,LinearEquiv.apply_symm_apply])
  exact (ordinary_eq_of_potential E U D hu a c w hw).trans hc

/-- The comparison works on the whole ordinary singular cohomology class.
A cycle or loop evaluated against it need not be smooth or subordinate to the cover. -/
theorem example_3_84_singular (x : ManifoldDeRham.Cohomology D 1) :
    ordinaryPeriodCohomology D 1 x =
      proposition_3_81_good hu hU ℂ 1 (example_3_84_global E U hU D hu x) := by
  obtain ⟨y,rfl⟩ := (toGlobal E U D hu 1).surjective x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨b,hb,he⟩ := cl_surj (example_3_84 E U hU (ScalarClass E U a))
  have e : example_3_84_global E U hU D hu (toGlobal E U D hu 1 (ScalarClass E U a)) = cl b hb :=
    (example_3_84_global_iff E U hU D hu a b hb).mpr
      ((example_3_84_iff E U hU a b hb).mp he.symm)
  exact (example_3_84_singular_rep E U hU D hu a b hb he.symm).trans
    (congrArg (proposition_3_81_good hu hU ℂ 1) e.symm)

theorem example_3_84_derived (x : ManifoldDeRham.Cohomology D 1) :
    ordinaryPeriodCohomology D 1 x =
      proposition_3_81_one hu hU ℂ (kappa (GX M ℂ) 1 hu (example_3_84_global E U hU D hu x)) := by
  rw [proposition_3_81_one_kappa,example_3_84_singular E U hU D hu]

end ANNS.ChapterII.Primitive
