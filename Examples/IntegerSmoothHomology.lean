module

import ANNS.ChapterI.OrdinaryIntegerPeriods

/-! I.8.41: actual integer homology, torsion included, and actual smooth-cycle integration. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open ANNS CategoryTheory Bundle
open scoped ContDiff Manifold Simplicial

universe u v
variable (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

example (q : ℕ) : Function.Bijective
    (SSet.homologyMap (SmoothSingular.subcomplex E M).ι (ModuleCat.of ℤ (ULift.{u} ℤ)) q).hom :=
  Integral.SmoothSingular.integer_homology_bijective E M q

example (W : TopologicalSpace.Opens M) (q : ℕ) : Function.Bijective
    (SSet.homologyMap (SmoothSingular.ordinarySubsetMap (E := E) (W : Set M))
      (ModuleCat.of ℤ (ULift.{u} ℤ)) q).hom :=
  Integral.SmoothSingular.integer_open_homology_bijective E M W q

variable [FiniteDimensional ℝ E]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

example (q : ℕ) (z : SmoothSingular.IntegerCycles (E := E) (M := M) q)
    (α : ManifoldDeRham.cycles A q) :
    SmoothSingular.ordinaryIntegerPeriod A q (ManifoldDeRham.classOf A q α)
      ((SSet.homologyMap (SmoothSingular.subcomplex E M).ι (ModuleCat.of ℤ (ULift.{u} ℤ)) q).hom
        (SmoothSingular.smoothIntegerCycleClass q z))=
          SmoothSingular.integerChainCurrent A q z.val α.val :=
  SmoothSingular.ordinaryIntegerPeriod_smooth_cycle A q z α
