module

public import ANNS.ChapterI.NativeIdentityPeriodDegreeZero
public import ANNS.ChapterI.NativeIdentityFlatZero
public import ANNS.ChapterI.SmoothSingularGeneralComparison

/-! # Actual periods on contractible adapted chart domains

In degree zero the literal integral is injective by point evaluation,
and both sides have dimension one. In positive degrees the two proved
Poincare lemmas apply. Empty domains are handled directly.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Bundle TopologicalSpace
open scoped ContDiff Manifold Simplicial

namespace ANNS.NativeIdentityFlat
open BundleConnection SmoothSingular SimplicialCochains

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def smoothOpenFunctionEquiv (U : Opens M) (p : ℕ) :
    Cohomology (subsetSimplicial E M (U : Set M)) ℂ p ≃ₗ[ℂ]
      Cohomology (SmallSingular.singular U) ℂ p :=
  (generalOpenOrdinaryEquiv E M U p).symm.trans
    (cohomologyIso ℂ (SmallSingular.subsetIso M (U : Set M)) p)

theorem openPeriodCohomology_empty_bijective (p : ℕ) :
    Bijective (openPeriodCohomology c hc A ht D ⊥ p) := by
  let : Subsingleton (Primal.Open.Space A ⊥ p) := ⟨fun α β ↦ Primal.Open.ext A (by
    intro x hx
    exact False.elim hx)⟩
  let : Subsingleton (NativeOpenFlat.Cohomology c hc A ⊥ p) := inferInstance
  let : Subsingleton (Cochain (subsetSimplicial E M (∅ : Set M)) ℂ p) := ⟨fun f g ↦ funext (fun s ↦
    (ordinary_empty_absurd M _ ((ordinarySubsetMap (E := E) ∅).app _ s)).elim)⟩
  let : Subsingleton (Cohomology (subsetSimplicial E M (∅ : Set M)) ℂ p) := inferInstance
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩

variable (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)
    [ContractibleSpace U]

include hU in
theorem openPeriodCohomology_contractible_zero_bijective (x : U) :
    Bijective (openPeriodCohomology c hc A ht D U 0) := by
  let a := (NativeOpenFlat.chartZeroEquiv c hc A U j hU x).trans
    ScalarPrimalForms.coefficientEquiv.toLinearEquiv
  let b := (smoothOpenFunctionEquiv (E := E) U 0).trans
    (AlgebraicTopology.singularFunctionCohomologyZeroEquiv U ℂ)
  let L : ℂ →ₗ[ℂ] ℂ := b.toLinearMap.comp ((openPeriodCohomology c hc A ht D U 0).comp a.symm.toLinearMap)
  have hL : Function.Injective L := b.injective.comp
    ((openPeriodCohomology_zero_injective c hc A ht D U).comp a.symm.injective)
  have hs : Surjective L := LinearMap.injective_iff_surjective.mp hL
  refine ⟨openPeriodCohomology_zero_injective c hc A ht D U,?_⟩
  intro y
  obtain ⟨z,hz⟩ := hs (b y)
  exact ⟨a.symm z,b.injective hz⟩

include hU in
theorem openPeriodCohomology_contractible_bijective (p : ℕ) :
    Bijective (openPeriodCohomology c hc A ht D U p) := by
  cases p with
  | zero => exact openPeriodCohomology_contractible_zero_bijective c hc A ht D U j hU (Classical.arbitrary U)
  | succ p =>
      let : Subsingleton (NativeOpenFlat.Cohomology c hc A U (p+1)) :=
        NativeOpenFlat.chart_contractible_positive c hc A U j hU p
      let : Subsingleton (Cohomology (SmallSingular.singular U) ℂ (p+1)) :=
        AlgebraicTopology.singularFunctionCohomology_positive U ℂ (p+1) (Nat.succ_ne_zero p)
      let : Subsingleton (Cohomology (subsetSimplicial E M (U : Set M)) ℂ (p+1)) :=
        (smoothOpenFunctionEquiv (E := E) U (p+1)).injective.subsingleton
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩

end ANNS.NativeIdentityFlat
