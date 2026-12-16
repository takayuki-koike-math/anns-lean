module

public import ANNS.ChapterII.ParallelLinearSections
public import ANNS.ChapterII.GoodParallelLeray

/-! # ANNS II.3.65, II.3.73, II.3.83. Parallel sections on a contractible open are identified by evaluation. -/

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

/-- Native coordinates on the fiber. The restriction to the open is zero outside it. -/
def value (U : Opens M) (x : M) : Parallel.sectionGroup c hc A U →ₗ[ℂ] (Fin r → ℂ) where
  toFun a := a.val.val x Fin.elim0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [T2Space M] [SigmaCompactSpace M] in
theorem value_restrict {U V : Opens M} (i : V ≤ U) (a : Parallel.sectionGroup c hc A U)
    {x : M} (hx : x ∈ V) :
    value hc A V x (Parallel.restriction c hc A i a) = value hc A U x a :=
  congrArg (fun L ↦ L Fin.elim0) (Open.restriction_apply A _ _ i a.val hx)

omit [T2Space M] [SigmaCompactSpace M] in
theorem value_injective {U : Opens M} [PreconnectedSpace U] {x : M} (hx : x ∈ U) :
    Function.Injective (value hc A U x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have hx' : a.val.val x = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [Subsingleton.elim v Fin.elim0]
    exact ha
  apply Subtype.ext
  apply Open.ext A
  intro y hy
  exact Eq.mp ((NativeOpenFlat.parallel_zero_locallyConstant c hc A U a.val a.property
    ).apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩) hx'

def valueEquiv {U : Opens M} [ContractibleSpace U] {x : M} (hx : x ∈ U) :
    Parallel.sectionGroup c hc A U ≃ₗ[ℂ] (Fin r → ℂ) :=
  LinearEquiv.ofBijective (value hc A U x) (by
    let e : Parallel.sectionGroup c hc A U ≃ₗ[ℂ] (Fin r → ℂ) :=
      (NonnegativeCohomology.zeroEquiv _ (NativeOpenFlat.d_square c hc A U)).symm.trans
      (NativeOpenFlat.contractibleZeroEquiv c hc A U)
    let : FiniteDimensional ℂ (Parallel.sectionGroup c hc A U) :=
      FiniteDimensional.of_injective e.toLinearMap e.injective
    have h := value_injective hc A hx
    exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℂ) (V := Parallel.sectionGroup c hc A U) (V₂ := Fin r → ℂ)
      (f := value hc A U x) e.finrank_eq).mp h⟩)

end ANNS.ChapterII.LocalDeRham.LinearPull
