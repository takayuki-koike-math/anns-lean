module

public import ANNS.ChapterI.NativeOpenConnection

/-! # The open-bundle connection is linear and commutes with restriction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.Primal.Open

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem coordinate_ext (U : Opens M) {α β : Space A U p}
    (h : ∀ j y,y ∈ domain A U j → coordinate A α.val j y=coordinate A β.val j y) : α=β := by
  apply ext A
  intro x hx
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  apply coordinate_injective_at A α.val β.val j hj
  apply h j (A.chart j x)
  refine ⟨(A.chart j).map_source hj,?_⟩
  change (A.chart j).symm (A.chart j x) ∈ U
  rwa [(A.chart j).left_inv hj]

def coordinateFormLM (U : Opens M) (j : A.Index) (y : E) : Space A U p →ₗ[ℂ]
    (E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) :=
  (LinearMap.proj y).comp ((Primal.coordinateLM A j).comp (space A U p).subtype)

def firstJetLM (U : Opens M) (j : A.Index) (y : E) (hy : y ∈ domain A U j) : Space A U p →ₗ[ℂ]
    (E →L[ℝ] E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) where
  toFun α := fderiv ℝ (coordinate A α.val j) y
  map_add' α β := by
    change fderiv ℝ (Primal.coordinateLM A j (α.val+β.val)) y=_
    rw [map_add]
    exact fderiv_add (((α.property.1 j).contDiffAt ((domain A U j).isOpen.mem_nhds hy)).differentiableAt (by simp))
      (((β.property.1 j).contDiffAt ((domain A U j).isOpen.mem_nhds hy)).differentiableAt (by simp))
  map_smul' z α := by
    change fderiv ℝ (Primal.coordinateLM A j (z • α.val)) y=_
    rw [map_smul]
    exact fderiv_const_smul (((α.property.1 j).contDiffAt ((domain A U j).isOpen.mem_nhds hy)).differentiableAt (by simp)) z

def localOperatorLM (Γ : PrimalAtlas A) (U : Opens M)
    (j : A.Index) (y : E) (hy : y ∈ domain A U j) :
    Space A U p →ₗ[ℂ] (E [⋀^Fin (p+1)]→L[ℝ] (Fin r → ℂ)) :=
  (ConnectionForms.jetOperator E (Fin r → ℂ) p (Γ.matrix j y)).toLinearMap.comp
    ((firstJetLM A U j y hy).prod (coordinateFormLM A U j y))

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem localOperatorLM_apply (Γ : PrimalAtlas A) (U : Opens M)
    (j : A.Index) (y : E) (hy : y ∈ domain A U j) (α : Space A U p) :
    localOperatorLM A Γ U j y hy α=localD A Γ α.val j y := rfl

def d (Γ : PrimalAtlas A) (U : Opens M) (p : ℕ) : Space A U p →ₗ[ℂ] Space A U (p+1) where
  toFun := smoothD A Γ U
  map_add' α β := by
    apply coordinate_ext A U
    intro j y hy
    change coordinateFormLM A U j y (smoothD A Γ U (α+β))=
      coordinateFormLM A U j y (smoothD A Γ U α+smoothD A Γ U β)
    rw [map_add]
    change coordinate A (smoothD A Γ U (α+β)).val j y=_
    rw [smoothD_coordinate A Γ U (α+β) j hy]
    rw [← localOperatorLM_apply A Γ U j y hy,map_add]
    exact congrArg₂ (·+·) (smoothD_coordinate A Γ U α j hy).symm (smoothD_coordinate A Γ U β j hy).symm
  map_smul' z α := by
    apply coordinate_ext A U
    intro j y hy
    change coordinateFormLM A U j y (smoothD A Γ U (z • α))=
      coordinateFormLM A U j y (z • smoothD A Γ U α)
    rw [map_smul]
    change coordinate A (smoothD A Γ U (z • α)).val j y=_
    rw [smoothD_coordinate A Γ U (z • α) j hy]
    rw [← localOperatorLM_apply A Γ U j y hy,map_smul]
    exact congrArg (z • ·) (smoothD_coordinate A Γ U α j hy).symm

theorem d_coordinate (Γ : PrimalAtlas A) (U : Opens M) (α : Space A U p)
    (j : A.Index) {y : E} (hy : y ∈ domain A U j) :
    coordinate A (d A Γ U p α).val j y=localD A Γ α.val j y :=
  smoothD_coordinate A Γ U α j hy

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem restriction_coordinate (U V : Opens M) (h : U ≤ V) (α : Space A V p)
    (j : A.Index) {y : E} (hy : y ∈ domain A U j) :
    coordinate A (restriction A U V h α).val j y=coordinate A α.val j y :=
  coordinate_congr_at A _ _ j y (restriction_apply A U V h α hy.2)

theorem restriction_d (Γ : PrimalAtlas A) (U V : Opens M) (h : U ≤ V) (α : Space A V p) :
    restriction A U V h (d A Γ V p α)=d A Γ U p (restriction A U V h α) := by
  apply coordinate_ext A U
  intro j y hy
  rw [restriction_coordinate A U V h _ j hy,d_coordinate A Γ V α j ⟨hy.1,h hy.2⟩,
    d_coordinate A Γ U _ j hy]
  have H := coordinate_eventuallyEq A (restriction A U V h α).val α.val U j hy
    (fun _ hx ↦ restriction_apply A U V h α hx)
  exact (ConnectionForms.covariantExterior_eventuallyEq E _ p (Γ.matrix j) H).symm

theorem globalEquiv_d (Γ : PrimalAtlas A) (α : Space A ⊤ p) :
    globalEquiv A (p+1) (d A Γ ⊤ p α)=Primal.d A Γ p (globalEquiv A p α) := by
  apply Subtype.ext
  funext x
  exact pack_apply A ⊤ (sectionD A Γ α.val) (sectionD_smoothOn A Γ ⊤ α.val α.property.1) trivial

end ANNS.BundleConnection.Primal.Open
