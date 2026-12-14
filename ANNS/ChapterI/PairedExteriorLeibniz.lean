module

public import ANNS.ChapterI.ExteriorProductLeibniz
public import ANNS.ChapterI.ExteriorWedgeSmooth

/-! # The actual paired exterior Leibniz rule in arbitrary degrees

The product is the existing vector/dual shuffle wedge. Its ordered slots are
reindexed explicitly, including the two different sum indices on the right.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open Function Equiv
open scoped ContDiff

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def reindex (e : ι ≃ κ) (a : Form E F ι) : Form E F κ where
  toAlternatingMap := a.toAlternatingMap.domDomCongr e
  cont := a.cont.comp (by fun_prop)

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem reindex_apply (e : ι ≃ κ) (a : Form E F ι) (v : κ → E) :
    reindex e a v=a (v ∘ e) := rfl

def reindexLM (e : ι ≃ κ) : Form E F ι →ₗ[ℂ] Form E F κ where
  toFun := reindex e
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def evaluationPairing : F →ₗ[ℝ] (F →L[ℂ] ℂ) →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun a b ↦ b a)
    (fun a c b ↦ b.map_add a c) (fun r a b ↦ b.map_smul_of_tower r a)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ F]

def reindexRealCLM (e : ι ≃ κ) : Form E F ι →L[ℝ] Form E F κ := by
  letI := finiteDimensional_form (E := E) (F := F) (κ := ι)
  exact (reindexLM e).toContinuousLinearMap.restrictScalars ℝ

variable {p q : ℕ}

def wedgeFinRealCLM : Form E F (Fin p) →L[ℝ]
    Form E (F →L[ℂ] ℂ) (Fin q) →L[ℝ] Form E ℂ (Fin (p+q)) :=
  ((reindexRealCLM (F := ℂ) finSumFinEquiv).postcomp (Form E (F →L[ℂ] ℂ) (Fin q))).comp
    (wedgeRealCLM (E := E) (F := F))

theorem wedgeFinRealCLM_apply (a : Form E F (Fin p)) (b : Form E (F →L[ℂ] ℂ) (Fin q)) :
    wedgeFinRealCLM a b=reindex finSumFinEquiv (wedge a b) := rfl

theorem alternation_wedge_left (f : E →L[ℝ] Form E F (Fin p))
    (b : Form E (F →L[ℂ] ℂ) (Fin q)) :
    ContinuousAlternatingMap.alternatizeUncurryFin (((wedgeFinRealCLM (F := F)).flip b).comp f)=
      reindex (ExteriorProduct.leftSumEquiv p q)
        (wedge (ContinuousAlternatingMap.alternatizeUncurryFin f) b) := by
  have h := ExteriorProduct.alternation_wedge_left evaluationPairing
    (ContinuousAlternatingMap.toAlternatingMapLinear.comp f.toLinearMap) b.toAlternatingMap
  rw [← ContinuousAlternatingMap.toAlternatingMap_alternatizeUncurryFin f] at h
  change AlternatingMap.alternatizeUncurryFin
    (ContinuousAlternatingMap.toAlternatingMapLinear.comp
      ((((wedgeFinRealCLM (F := F)).flip b).comp f).toLinearMap))=_ at h
  rw [← ContinuousAlternatingMap.toAlternatingMap_alternatizeUncurryFin] at h
  ext v
  exact congrArg (fun a ↦ a v) h

theorem alternation_wedge_right (a : Form E F (Fin p))
    (g : E →L[ℝ] Form E (F →L[ℂ] ℂ) (Fin q)) :
    ContinuousAlternatingMap.alternatizeUncurryFin ((wedgeFinRealCLM a).comp g)=
      ((-1 : ℤ)^p) • reindex (ExteriorProduct.rightSumEquiv p q)
        (wedge a (ContinuousAlternatingMap.alternatizeUncurryFin g)) := by
  have h := ExteriorProduct.alternation_wedge_right evaluationPairing a.toAlternatingMap
    (ContinuousAlternatingMap.toAlternatingMapLinear.comp g.toLinearMap)
  rw [← ContinuousAlternatingMap.toAlternatingMap_alternatizeUncurryFin g] at h
  change AlternatingMap.alternatizeUncurryFin
    (ContinuousAlternatingMap.toAlternatingMapLinear.comp
      (((wedgeFinRealCLM a).comp g).toLinearMap))=_ at h
  rw [← ContinuousAlternatingMap.toAlternatingMap_alternatizeUncurryFin] at h
  ext v
  exact congrArg (fun b ↦ b v) h

theorem extDeriv_wedge (α : E → Form E F (Fin p))
    (β : E → Form E (F →L[ℂ] ℂ) (Fin q)) {x : E}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    extDeriv (fun y ↦ wedgeFinRealCLM (α y) (β y)) x=
      reindex (ExteriorProduct.leftSumEquiv p q) (wedge (extDeriv α x) (β x))+
        ((-1 : ℤ)^p) • reindex (ExteriorProduct.rightSumEquiv p q) (wedge (α x) (extDeriv β x)) := by
  have hd : fderiv ℝ (fun y ↦ wedgeFinRealCLM (α y) (β y)) x=
      (((wedgeFinRealCLM (F := F)).flip (β x)).comp (fderiv ℝ α x))+
        ((wedgeFinRealCLM (α x)).comp (fderiv ℝ β x)) := by
    have h := (wedgeFinRealCLM (E := E) (F := F)).hasFDerivAt_of_bilinear hα.hasFDerivAt hβ.hasFDerivAt
    apply ContinuousLinearMap.ext
    intro u
    exact (congrArg (fun L ↦ L u) h.fderiv).trans (add_comm _ _)
  rw [extDeriv,hd,ContinuousAlternatingMap.alternatizeUncurryFin_add,
    alternation_wedge_left,alternation_wedge_right]
  rfl

end ANNS.ExteriorPairing
