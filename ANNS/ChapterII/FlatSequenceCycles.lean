module

public import ANNS.ChapterII.FlatSequenceForms

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Direct instance paths for the closed-form submodules. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal OrderedCech
open Filter Topology
open scoped ContDiff Manifold

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] {c : CousinData.Cocycle J M B} (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

local instance primalCyclesGroup (q : ℕ) :
    AddCommGroup (NonnegativeCohomology.cycles (C := fun p ↦ ↥(BundleConnection.Primal.Forms A p))
      (FlatPrimalDeRham.d c hc A) q) :=
  Submodule.addCommGroup (R := ℂ) (M := ↥(BundleConnection.Primal.Forms A q))
    (NonnegativeCohomology.cycles (C := fun p ↦ ↥(BundleConnection.Primal.Forms A p))
      (FlatPrimalDeRham.d c hc A) q)

local instance primalCyclesModule (q : ℕ) :
    Module ℂ (NonnegativeCohomology.cycles (C := fun p ↦ ↥(BundleConnection.Primal.Forms A p))
      (FlatPrimalDeRham.d c hc A) q) :=
  (NonnegativeCohomology.cycles (C := fun p ↦ ↥(BundleConnection.Primal.Forms A p))
    (FlatPrimalDeRham.d c hc A) q).module

end ANNS.ChapterII.LocalDeRham.LinearPull
