module

public import ANNS.ChapterII.PrimitiveCoverTotal

/-! # ANNS II.3.83–84. Match the local system and de Rham representatives on every open cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.Cover

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open NativeCechForms NativeCechFlat LocalDeRham
open OrderedCech.Comparison OrderedCech.Parallel
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
variable {κ : Type} (U : κ → Opens M)

open Descent
variable (hu : iSup U = ⊤)

def onUnion (m : ℕ) :
    NativeOpenFlat.Cohomology c hc A (ambient U) m ≃ₗ[ℂ] FlatPrimalDeRham.Cohomology c hc A m :=
  (moveTop c hc A (ambient U) hu m).symm.trans (NativeOpenFlat.topCohomologyEquiv c hc A m)

theorem onUnion_total (m : ℕ) (v : NativeOpenFlat.Cohomology c hc A (ambient U) m) :
    globalTotalEquiv c hc A U hu m (onUnion c hc A U hu m v) =
      globalGeneralTotalEquiv c hc A U m v := by
  obtain ⟨y,rfl⟩ := (moveTop c hc A (ambient U) hu m).surjective v
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [onUnion,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact global_move c hc A U hu m z

theorem example_3_83_cover (a : Form c hc A U) (z : Cycle c hc A U) :
    onUnion c hc A U hu 1 (formClass c hc A U a) =
      example_3_83 c hc A 1 (kappa (sheaf c hc A) 1 hu (classes c hc A U 1 z)) ↔
    ∃ f : Cochain A U 0 0, Simultaneous c hc A U a z f := by
  rw [← (globalTotalEquiv c hc A U hu 1).injective.eq_iff,onUnion_total,parallel_edge,
    total_iff]

theorem example_3_83_partition (z : Cycle c hc A U) :
    example_3_83 c hc A 1 (kappa (sheaf c hc A) 1 hu (classes c hc A U 1 z)) =
      onUnion c hc A U hu 1 (formClass c hc A U (glued c hc A U z)) :=
  ((example_3_83_cover c hc A U hu (glued c hc A U z) z).mpr
    ⟨weighted c hc A U z,weighted_d _ _ _ _ _,weighted_delta _ _ _ _ _⟩).symm

end ANNS.ChapterII.Primitive.Cover
