module

public import ANNS.ChapterI.NativeOpenChartPoincare
public import ANNS.ChapterI.ConnectedOpenZeroCohomology

/-! # Actual constant sections for identity-transition flat coefficients

The assumption says that the given Cousin cocycle has identity transition
maps on its overlaps. Constant vectors then give genuine global parallel
sections, and their restrictions are compatible on arbitrary open sets.
No simply-connectedness or global base chart is required.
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

local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) := inferInstanceAs (NormedAddCommGroup E)
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) := inferInstanceAs (NormedSpace ℝ E)

include ht in
theorem trivialization_identity (j : A.Index) (x : M) (hx : x ∈ (A.chart j).source)
    (v : c.NativeFiber (F := Fin r → ℂ) hc x) :
    ((trivializationAt (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc) (A.point j)).continuousLinearMapAt ℂ x) v=v := by
  have hi : x ∈ c.U (c.cover (A.point j)).choose := A.coefficientCover.source_subset j hx
  change (((c.flatVectorCore hc).localTriv (c.cover (A.point j)).choose).continuousLinearMapAt ℂ x) v=v
  rw [(c.flatVectorCore hc).localTriv_continuousLinearMapAt hi]
  change c.transition (c.cover (A.point j)).choose (c.cover x).choose x •
    (show Fin r → ℂ from v)=(show Fin r → ℂ from v)
  rw [ht _ _ x hi (c.cover x).choose_spec,one_smul]

def constantSection (v : Fin r → ℂ) : Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) 0 :=
  fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ,E) x) (Fin 0) v

include ht in
theorem constantSection_coordinate (v : Fin r → ℂ) (j : A.Index) {y : E}
    (hy : y ∈ (A.chart j).target) :
    coordinate A (constantSection c hc v) j y=ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) v := by
  apply ContinuousAlternatingMap.ext
  intro w
  exact trivialization_identity c hc A ht j ((A.chart j).symm y) ((A.chart j).map_target hy) v

def constantForm (U : Opens M) (v : Fin r → ℂ) : Open.Space A U 0 :=
  Open.pack A U (constantSection c hc v) (fun j ↦ by
    apply (contDiffOn_const : ContDiffOn ℝ ∞
      (fun _ : E ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) v) (Open.domain A U j)).congr
    intro y hy
    exact constantSection_coordinate c hc A ht v j hy.1)

theorem constantForm_apply (U : Opens M) (v : Fin r → ℂ) {x : M} (hx : x ∈ U)
    (w : Fin 0 → TangentSpace 𝓘(ℝ,E) x) : (constantForm c hc A ht U v).val x w=v := by
  rw [constantForm,Open.pack_apply A U _ _ hx]
  rfl

theorem constantForm_coordinate (U : Opens M) (v : Fin r → ℂ) (j : A.Index) {y : E}
    (hy : y ∈ Open.domain A U j) :
    coordinate A (constantForm c hc A ht U v).val j y=
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) v := by
  unfold constantForm
  rw [Open.coordinate_congr_at A _ (constantSection c hc v) j y
    (Open.pack_apply A U _ _ hy.2)]
  exact constantSection_coordinate c hc A ht v j hy.1

theorem constantForm_closed (U : Opens M) (v : Fin r → ℂ) :
    NativeOpenFlat.d c hc A U 0 (constantForm c hc A ht U v)=0 := by
  apply Open.ext A
  intro x hx
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  apply coordinate_injective_at A _ _ j hj
  have hy : A.chart j x ∈ Open.domain A U j :=
    ⟨(A.chart j).map_source hj,by change (A.chart j).symm (A.chart j x) ∈ U; rwa [(A.chart j).left_inv hj]⟩
  rw [NativeOpenFlat.d,Open.d_coordinate A (c.nativePrimalConnection hc A) U _ j hy,c.nativePrimal_localD]
  have he : coordinate A (constantForm c hc A ht U v).val j =ᶠ[𝓝 (A.chart j x)]
      (fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) v) := by
    filter_upwards [(Open.domain A U j).isOpen.mem_nhds hy] with y hy
    exact constantForm_coordinate c hc A ht U v j hy
  rw [he.extDeriv_eq]
  change extDeriv (fun _ : E ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) v) _=
    (coordinateLM A j 0) _
  rw [map_zero]
  simp only [extDeriv,fderiv_const_apply]
  exact map_zero _

def constantLM (U : Opens M) : (Fin r → ℂ) →ₗ[ℂ] Open.Space A U 0 where
  toFun := constantForm c hc A ht U
  map_add' v w := by
    apply Open.ext A
    intro x hx
    ext a
    simp only [Submodule.coe_add,Pi.add_apply,ContinuousAlternatingMap.add_apply,
      constantForm_apply c hc A ht U _ hx]
  map_smul' z v := by
    apply Open.ext A
    intro x hx
    ext a
    simp only [Submodule.coe_smul,Pi.smul_apply,ContinuousAlternatingMap.smul_apply,
      constantForm_apply c hc A ht U _ hx,RingHom.id_apply]

theorem restriction_constant (U V : Opens M) (h : U ≤ V) (v : Fin r → ℂ) :
    Open.restriction A U V h (constantForm c hc A ht V v)=constantForm c hc A ht U v := by
  apply Open.ext A
  intro x hx
  ext a
  rw [Open.restriction_apply A U V h _ hx,constantForm_apply c hc A ht V v (h hx),
    constantForm_apply c hc A ht U v hx]

end ANNS.NativeIdentityFlat
