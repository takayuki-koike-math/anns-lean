module

public import ANNS.ChapterI.BundlePrimalConnection

/-! # The vector space of genuine smooth primal bundle forms

Elements are dependent alternating forms on actual tangent and coefficient
fibers, smooth in the existing coefficient charts. The differential below is
the previously constructed primal connection, not a transported substitute.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.Primal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}

def coordinateLM (j : A.Index) : Section (E := E) (B := B) p →ₗ[ℂ]
    (E → E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) where
  toFun α := coordinate A α j
  map_add' α β := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    exact ((trivializationAt (Fin r → ℂ) B (A.point j)).continuousLinearMapAt ℂ ((A.chart j).symm y)).map_add _ _
  map_smul' z α := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    exact ((trivializationAt (Fin r → ℂ) B (A.point j)).continuousLinearMapAt ℂ ((A.chart j).symm y)).map_smul z _

def space (p : ℕ) : Submodule ℂ (Section (E := E) (B := B) p) where
  carrier := {α | ∀ j,ContDiffOn ℝ ∞ (coordinate A α j) (A.chart j).target}
  zero_mem' := by
    intro j
    change ContDiffOn ℝ ∞ (coordinateLM A j 0) _
    rw [map_zero]
    exact contDiffOn_const
  add_mem' hα hβ := by
    intro j
    change ContDiffOn ℝ ∞ (coordinateLM A j (_+_)) _
    rw [map_add]
    exact (hα j).add (hβ j)
  smul_mem' z α hα := by
    intro j
    change ContDiffOn ℝ ∞ (coordinateLM A j (z • α)) _
    rw [map_smul]
    exact (hα j).const_smul z

abbrev Forms (p : ℕ) := space A p

theorem forms_ext (α β : Forms A p)
    (h : ∀ j y,y ∈ (A.chart j).target → coordinate A α.val j y=coordinate A β.val j y) : α=β := by
  apply Subtype.ext
  funext x
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  exact coordinate_injective_at A α.val β.val j hj (h j (A.chart j x) ((A.chart j).map_source hj))

def coordinateFormLM (j : A.Index) (y : E) : Forms A p →ₗ[ℂ]
    (E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) :=
  (LinearMap.proj y).comp ((coordinateLM A j).comp (space A p).subtype)

def firstJetLM (j : A.Index) (y : E) (hy : y ∈ (A.chart j).target) : Forms A p →ₗ[ℂ]
    (E →L[ℝ] E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) where
  toFun α := fderiv ℝ (coordinate A α.val j) y
  map_add' α β := by
    change fderiv ℝ (coordinateLM A j (α.val+β.val)) y=_
    rw [map_add]
    exact fderiv_add (((α.property j).contDiffAt ((A.chart j).open_target.mem_nhds hy)).differentiableAt (by simp))
      (((β.property j).contDiffAt ((A.chart j).open_target.mem_nhds hy)).differentiableAt (by simp))
  map_smul' z α := by
    change fderiv ℝ (coordinateLM A j (z • α.val)) y=_
    rw [map_smul]
    exact fderiv_const_smul (((α.property j).contDiffAt ((A.chart j).open_target.mem_nhds hy)).differentiableAt (by simp)) z

def localOperatorLM (Γ : PrimalAtlas A) (j : A.Index) (y : E) (hy : y ∈ (A.chart j).target) :
    Forms A p →ₗ[ℂ] (E [⋀^Fin (p+1)]→L[ℝ] (Fin r → ℂ)) :=
  (ConnectionForms.jetOperator E (Fin r → ℂ) p (Γ.matrix j y)).toLinearMap.comp
    ((firstJetLM A j y hy).prod (coordinateFormLM A j y))

theorem localOperatorLM_apply (Γ : PrimalAtlas A) (j : A.Index) (y : E)
    (hy : y ∈ (A.chart j).target) (α : Forms A p) :
    localOperatorLM A Γ j y hy α=localD A Γ α.val j y := rfl

variable [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

def smoothD (Γ : PrimalAtlas A) (α : Forms A p) : Forms A (p+1) :=
  ⟨sectionD A Γ α.val,sectionD_coordinate_smooth A Γ α.val α.property⟩

theorem smoothD_coordinate (Γ : PrimalAtlas A) (α : Forms A p) (j : A.Index)
    {y : E} (hy : y ∈ (A.chart j).target) :
    coordinate A (smoothD A Γ α).val j y=localD A Γ α.val j y :=
  coordinate_sectionD A Γ α.val α.property j hy

def d (Γ : PrimalAtlas A) (p : ℕ) : Forms A p →ₗ[ℂ] Forms A (p+1) where
  toFun := smoothD A Γ
  map_add' α β := by
    apply forms_ext A
    intro j y hy
    change coordinateFormLM A j y (smoothD A Γ (α+β))=coordinateFormLM A j y (smoothD A Γ α+smoothD A Γ β)
    rw [map_add]
    change coordinate A (smoothD A Γ (α+β)).val j y=_
    rw [smoothD_coordinate A Γ (α+β) j hy]
    rw [← localOperatorLM_apply A Γ j y hy,map_add]
    exact congrArg₂ (·+·) (smoothD_coordinate A Γ α j hy).symm (smoothD_coordinate A Γ β j hy).symm
  map_smul' z α := by
    apply forms_ext A
    intro j y hy
    change coordinateFormLM A j y (smoothD A Γ (z • α))=coordinateFormLM A j y (z • smoothD A Γ α)
    rw [map_smul]
    change coordinate A (smoothD A Γ (z • α)).val j y=_
    rw [smoothD_coordinate A Γ (z • α) j hy]
    rw [← localOperatorLM_apply A Γ j y hy,map_smul]
    exact congrArg (z • ·) (smoothD_coordinate A Γ α j hy).symm

end ANNS.BundleConnection.Primal
