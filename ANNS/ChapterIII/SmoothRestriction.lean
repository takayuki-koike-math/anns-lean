module

public import ANNS.ChapterIII.HolomorphicClosed
public import ANNS.ChapterI.SmoothCoordinateOperators
public import ANNS.ChapterI.OpenCompactCover
public import ANNS.ChapterI.SmoothFunctionMontel

/-! # ANNS III.1, p.365. Forgetting the higher derivatives in I.6.41 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ANNS.ChapterIII.Holomorphic

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Set Filter
open scoped Topology ContDiff UniformConvergence

variable {n : ℕ} {V : Opens (H n)}

attribute [local instance] loc

open SmoothFunctions Topology

variable (K : CompactCover (V : Set (H n))) (hK : K.CoversLocally)

/-- The compact convergence uniformity is the additive group uniformity. -/
theorem uniform_additive (V : Opens (H n)) : IsUniformAddGroup C(V,ℂ) := by
  let L : C(V,ℂ) →+ (V →ᵤ[{s | IsCompact s}] ℂ) :=
    ⟨⟨ContinuousMap.toUniformOnFunIsCompact,rfl⟩,fun _ _ ↦ rfl⟩
  exact IsUniformInducing.isUniformAddGroup L
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing

def forgetLM : Space V.isOpen K →ₗ[ℂ] C(V,ℂ) where
  toFun f := ⟨fun x ↦ f.val x.val, f.property.1.continuousOn.comp_continuous
    continuous_subtypeVal (fun x ↦ x.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forget_injective : Function.Injective (forgetLM K) := by
  intro f g he
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ V
  · exact DFunLike.congr_fun he ⟨x,hx⟩
  · exact (f.property.2 x hx).trans (g.property.2 x hx).symm

include hK in
theorem forget_continuous : Continuous (forgetLM K) := by
  let : IsUniformAddGroup C(V,ℂ) := uniform_additive V
  let : CompleteSpace (Space V.isOpen K) := completeSpace V.isOpen K hK
  let : ContinuousSMul ℝ (Space V.isOpen K) := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ (Space V.isOpen K) :=
    (withSeminorms V.isOpen K).toLocallyConvexSpace
  apply FrechetClosedGraph.continuous_of_graph_closed ((forgetLM K).restrictScalars ℝ)
  have hc : IsClosed {p : Space V.isOpen K × C(V,ℂ) | ∀ x : V, p.2 x = p.1.val x.val} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq
      ((show Continuous (fun f : C(V,ℂ) ↦ f x) from continuous_eval_const x).comp continuous_snd)
      ((evaluation V.isOpen K x.val x.property).continuous.comp continuous_fst)
  convert hc using 1
  ext p
  change (p.2 = forgetLM K p.1) ↔ ∀ x : V, p.2 x = p.1.val x.val
  exact ⟨fun h x ↦ DFunLike.congr_fun h x, fun h ↦ ContinuousMap.ext (g := forgetLM K p.1) h⟩

/-- The ambient closed subspace of smooth functions. Membership will be tested by ∂̄. -/
def analyticKernel : Submodule ℂ (Space V.isOpen K) :=
  (compactAlgebra V).toSubmodule.comap (forgetLM K)

include hK in
theorem kernel_closed : IsClosed (analyticKernel K : Set (Space V.isOpen K)) :=
  (compactAlgebra_closed V).preimage (forget_continuous K hK)

theorem mem_kernel {f : Space V.isOpen K} :
    f ∈ analyticKernel K ↔ AnalyticOnNhd ℂ f.val V := by
  constructor
  · rintro ⟨g,hg,he⟩ x hx
    exact (hg x hx).congr (show g =ᶠ[𝓝 x] f.val from
      (V.isOpen.eventually_mem hx).mono fun y hy ↦ he ⟨y,hy⟩)
  · exact fun h ↦ ⟨f.val,h,fun _ ↦ rfl⟩

end ANNS.ChapterIII.Holomorphic
