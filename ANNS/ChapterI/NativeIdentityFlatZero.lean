module

public import ANNS.ChapterI.NativeIdentityFlatConstants
public import ANNS.ChapterI.NativeChartSingularComparison

/-! # Identity-transition parallel zero-forms on contractible chart domains

The actual constant-section map is bijective onto the kernel of the
actual connection. Chart evaluation proves this, so the result retains
the prescribed coefficient identification for restrictions and Cech maps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeIdentityFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)

def constantCycles (U : Opens M) : (Fin r → ℂ) →ₗ[ℂ] (NativeOpenFlat.d c hc A U 0).ker :=
  (constantLM c hc A ht U).codRestrict _ (constantForm_closed c hc A ht U)

variable (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)
    [ContractibleSpace U] (x : U)

def zeroCyclesEquiv : (NativeOpenFlat.d c hc A U 0).ker ≃ₗ[ℂ] (Fin r → ℂ) := by
  let e : NativeOpenFlat.Cohomology c hc A U 0 ≃ₗ[ℂ]
      (NativeOpenFlat.d c hc A U 0).ker := Submodule.quotEquivOfEqBot _ rfl
  exact e.symm.trans (NativeOpenFlat.chartZeroEquiv c hc A U j hU x)

theorem zeroCyclesEquiv_constant (v : Fin r → ℂ) :
    zeroCyclesEquiv c hc A U j hU x (constantCycles c hc A ht U v)=v := by
  change Open.chartToOpen A U j (constantForm c hc A ht U v) (A.chart j x.val)
    (fun i : Fin 0 ↦ i.elim0)=v
  have hy : A.chart j x.val ∈ Open.domain A U j :=
    ⟨(A.chart j).map_source (hU x.property),by
      change (A.chart j).symm (A.chart j x.val) ∈ U
      rw [(A.chart j).left_inv (hU x.property)]
      exact x.property⟩
  rw [Open.chartToOpen_apply A U j _ hy,constantForm_coordinate c hc A ht U v j hy]
  rfl

def constantCyclesEquiv : (Fin r → ℂ) ≃ₗ[ℂ] (NativeOpenFlat.d c hc A U 0).ker :=
  LinearEquiv.ofBijective (constantCycles c hc A ht U) (by
    constructor
    · intro v w h
      have h' := congrArg (zeroCyclesEquiv c hc A U j hU x) h
      simpa only [zeroCyclesEquiv_constant] using h'
    · intro a
      refine ⟨zeroCyclesEquiv c hc A U j hU x a,(zeroCyclesEquiv c hc A U j hU x).injective ?_⟩
      exact zeroCyclesEquiv_constant c hc A ht U j hU x _)

theorem constantCyclesEquiv_apply (v : Fin r → ℂ) :
    (constantCyclesEquiv c hc A ht U j hU x v).val=constantForm c hc A ht U v := rfl

end ANNS.NativeIdentityFlat
