module

public import ANNS.ChapterI.NativeIdentityOpenPeriodCochain
public import ANNS.ChapterI.SmoothSingularZeroIntegral
public import ANNS.ChapterI.SmoothSingularConstants
public import ANNS.ChapterI.NonnegativeCohomologyExactness

/-! # Degree-zero actual periods are point evaluation and are injective

The zero-simplex integral has unit volume. Evaluating on constant
zero-simplices detects the original local scalar form pointwise, hence
also detects its genuine degree-zero cohomology class.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Simplicial

namespace ANNS.NativeIdentityFlat
open BundleConnection SmoothSingular

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

theorem simplexPeriod_zero (σ : Simplex E M 0) (α : Primal.Forms A 0) :
    simplexPeriod c hc A ht D σ α=α.val (σ.val SimplexCurrents.zeroPoint) (fun i : Fin 0 ↦ i.elim0) 0 := by
  rw [simplexPeriod_apply,SimplexCurrents.zero_simplex_integral]
  calc
    _ = α.val ((extension σ).map default) (fun i : Fin 0 ↦ i.elim0) 0 :=
      congrArg (fun v ↦ α.val ((extension σ).map default) v 0) (Subsingleton.elim _ _)
    _ = _ := congrArg (fun x : M ↦ α.val x (fun i : Fin 0 ↦ i.elim0) 0)
      (extension_apply σ SimplexCurrents.zeroPoint)

variable [T2Space M] [SigmaCompactSpace M]

theorem openSimplexPeriod_zero (U : Opens M) (σ : Simplex E M 0) (hσ : ∀ x,σ.val x ∈ U)
    (α : Primal.Open.Space A U 0) :
    openSimplexPeriod c hc A ht D U σ hσ α=α.val (σ.val SimplexCurrents.zeroPoint) (fun i : Fin 0 ↦ i.elim0) 0 := by
  change simplexPeriod c hc A ht D σ
    (Primal.Open.compactExtension A U (imageCompact σ) (imageCompact_subset σ U hσ) 0 α)=_
  rw [simplexPeriod_zero]
  exact congrArg (fun η ↦ η (fun i : Fin 0 ↦ i.elim0) 0)
    (Primal.Open.compactExtension_on A U (imageCompact σ) (imageCompact_subset σ U hσ) 0 α
      (mem_imageCompact σ SimplexCurrents.zeroPoint))

theorem openPeriodCochain_point (U : Opens M) (α : Primal.Open.Space A U 0) (x : M) (hx : x ∈ U) :
    openPeriodCochain c hc A ht D U 0 α (constantInSubset (E := E) x hx 0)=
      α.val x (fun i : Fin 0 ↦ i.elim0) 0 := by
  change openPeriodCochain c hc A ht D U 0 α (toSubset (constant x 0) (fun _ ↦ hx))=_
  rw [openPeriodCochain_apply,openSimplexPeriod_zero]
  rfl

theorem openPeriodCochain_zero_injective (U : Opens M) : Injective (openPeriodCochain c hc A ht D U 0) := by
  intro α β h
  apply Primal.Open.ext A
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  funext i
  have hv : v=(fun j : Fin 0 ↦ j.elim0) := Subsingleton.elim _ _
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  rw [hv]
  have he := congrFun h (constantInSubset (E := E) x hx 0)
  rw [openPeriodCochain_point,openPeriodCochain_point] at he
  exact he

theorem openPeriodCohomology_zero_injective (U : Opens M) : Injective (openPeriodCohomology c hc A ht D U 0) := by
  intro x y hxy
  apply (NonnegativeCohomology.zeroEquiv (NativeOpenFlat.d c hc A U) (NativeOpenFlat.d_square c hc A U)).injective
  apply Subtype.ext
  apply openPeriodCochain_zero_injective c hc A ht D U
  have he := congrArg
    (NonnegativeCohomology.zeroEquiv (SimplicialCochains.differential (subsetSimplicial E M (U : Set M)) ℂ)
      (SimplicialCochains.differential_square (subsetSimplicial E M (U : Set M)) ℂ)) hxy
  change NonnegativeCohomology.zeroEquiv _ _
      (NonnegativeCohomology.cohomologyMap (NativeOpenFlat.d c hc A U) (NativeOpenFlat.d_square c hc A U)
        _ _ (openPeriodCochain c hc A ht D U) (openPeriodCochain_d c hc A ht D U) 0 x)=
    NonnegativeCohomology.zeroEquiv _ _
      (NonnegativeCohomology.cohomologyMap (NativeOpenFlat.d c hc A U) (NativeOpenFlat.d_square c hc A U)
        _ _ (openPeriodCochain c hc A ht D U) (openPeriodCochain_d c hc A ht D U) 0 y) at he
  rw [NonnegativeCohomology.zeroEquiv_map,NonnegativeCohomology.zeroEquiv_map] at he
  exact congrArg Subtype.val he

end ANNS.NativeIdentityFlat
