module

public import ANNS.ChapterI.NativeRestrictionDescent
public import ANNS.ChapterI.NativeOpenParallelCohomology
public import ANNS.ChapterI.ZeroFormConstancy

/-! # Injectivity of restriction of flat sections and contractible pairs -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))



local instance zeroPropSpaceAdd (W : Opens M) : ∀ p,AddCommGroup (Open.Space A W p) := fun _ ↦ inferInstance
local instance zeroPropSpaceModule (W : Opens M) : ∀ p,Module ℂ (Open.Space A W p) := fun _ ↦ inferInstance
local instance zeroPropCycleAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).addCommGroup
local instance zeroPropCycleModule (W : Opens M) (p : ℕ) :
    Module ℂ (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).module
local instance zeroPropAdd (W : Opens M) (p : ℕ) : AddCommGroup (Cohomology c hc A W p) :=
  Submodule.Quotient.addCommGroup _
local instance zeroPropModule (W : Opens M) (p : ℕ) : Module ℂ (Cohomology c hc A W p) :=
  Submodule.Quotient.module _

open BundleConnection NonnegativeCohomology

variable (U V : Opens M)

theorem parallel_zero_locallyConstant (α : Open.Space A V 0) (hα : d c hc A V 0 α=0) :
    IsLocallyConstant (fun x : V ↦ α.val x.val=0) := by
  have hz (j : A.Index) (x : M) (hx : x ∈ (A.chart j).source) :
      α.val x=0 ↔ Primal.coordinate A α.val j (A.chart j x)=0 := by
    have h0 : Primal.coordinate A (0 : Open.Space A V 0).val j (A.chart j x)=0 :=
      congrFun (map_zero (Primal.coordinateLM (p := 0) A j)) _
    constructor
    · intro he
      refine Eq.trans ?_ h0
      apply Open.coordinate_congr_at
      rw [(A.chart j).left_inv hx]
      exact he
    · intro he
      exact Primal.coordinate_injective_at A α.val (0 : Open.Space A V 0).val j hx (he.trans h0.symm)
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  obtain ⟨j,hj⟩ := A.modelCover.covers x.val
  have hy : A.chart j x.val ∈ Open.domain A V j :=
    ⟨(A.chart j).map_source hj,by
      change (A.chart j).symm (A.chart j x.val) ∈ V
      rw [(A.chart j).left_inv hj]
      exact x.property⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (Open.domain A V j).isOpen _ hy
  refine ⟨Subtype.val ⁻¹' ((A.chart j).source ∩ (A.chart j) ⁻¹' Metric.ball (A.chart j x.val) r),
    ((A.chart j).isOpen_inter_preimage Metric.isOpen_ball).preimage continuous_subtypeVal,
    ⟨hj,Metric.mem_ball_self hr⟩,?_⟩
  intro z hz'
  have hc' : Set.EqOn (extDeriv (Primal.coordinate A α.val j)) 0 (Metric.ball (A.chart j x.val) r) := by
    intro y hy'
    rw [← c.nativePrimal_localD hc A,← Open.d_coordinate A (c.nativePrimalConnection hc A) V α j (hball hy')]
    change Primal.coordinate A (d c hc A V 0 α).val j y=0
    rw [hα]
    exact congrFun (map_zero (Primal.coordinateLM (p := 1) A j)) _
  have he := FormHomotopy.closed_zero_form_constant Metric.isOpen_ball
    (convex_ball (A.chart j x.val) r).isPreconnected ((α.property.1 j).mono hball)
    hc' hz'.2 (Metric.mem_ball_self hr)
  exact propext ((hz j z.val hz'.1).trans (he ▸ (hz j x.val hj).symm))

theorem cohomologyRestriction_zero_injective (h : U ≤ V) [PreconnectedSpace V] (x : U) :
    Injective (cohomologyRestriction c hc A U V h 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  refine Quotient.inductionOn a ?_
  intro α ha
  have he : Open.restriction A U V h α.val=0 := by
    exact congrArg (fun z ↦ (zeroEquiv _ (d_square c hc A U) z).val) ha
  have hx : α.val.val x.val=0 := by
    rw [← Open.restriction_apply A U V h α.val x.property,he]
    rfl
  have h0 : α=0 := by
    apply Subtype.ext
    apply Open.ext A
    intro y hy
    exact Eq.mp ((parallel_zero_locallyConstant c hc A V α.val α.property).apply_eq_of_preconnectedSpace
      ⟨x.val,h x.property⟩ ⟨y,hy⟩) hx
  change classOf _ (d_square c hc A V) 0 α=0
  rw [h0,map_zero]

variable [T2Space M] [SigmaCompactSpace M]

theorem cohomologyRestriction_contractible (h : U ≤ V) [ContractibleSpace U] [ContractibleSpace V]
    (p : ℕ) : Bijective (cohomologyRestriction c hc A U V h p) := by
  cases p with
  | zero =>
    let a := contractibleZeroEquiv c hc A V
    let b := contractibleZeroEquiv c hc A U
    let L := b.toLinearMap.comp ((cohomologyRestriction c hc A U V h 0).comp a.symm.toLinearMap)
    have hi := cohomologyRestriction_zero_injective c hc A U V h (Classical.arbitrary U)
    have hL : Injective L := b.injective.comp (hi.comp a.symm.injective)
    refine ⟨hi,fun y ↦ ?_⟩
    obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp hL) (b y)
    exact ⟨a.symm z,b.injective hz⟩
  | succ p =>
    let := contractible_positive c hc A U p
    let := contractible_positive c hc A V p
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩

end ANNS.NativeOpenFlat
