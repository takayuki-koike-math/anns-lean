module

public import ANNS.ChapterI.PairedExteriorLeibniz

/-! # Scalar shuffle exterior products as continuous complex bilinear maps

Scalar multiplication identifies a complex number with a complex-linear
functional on the complex line. The already proved vector/dual wedge therefore
gives the ordinary scalar wedge, with precisely the same shuffle normalization.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 200000
open Function Equiv
open scoped ContDiff

namespace ANNS.ScalarExteriorProduct
open ExteriorPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}

def dualize (a : Form E ℂ (Fin q)) : Form E (ℂ →L[ℂ] ℂ) (Fin q) :=
  ((ContinuousLinearMap.lsmul ℂ ℂ).restrictScalars ℝ).compContinuousAlternatingMap a

theorem dualize_apply (a : Form E ℂ (Fin q)) (v : Fin q → E) (z : ℂ) :
    dualize a v z=a v*z := rfl

def dualizeLM : Form E ℂ (Fin q) →ₗ[ℂ] Form E (ℂ →L[ℂ] ℂ) (Fin q) where
  toFun := dualize
  map_add' a b := by
    apply ContinuousAlternatingMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro z
    exact add_mul (a v) (b v) z
  map_smul' z a := by
    apply ContinuousAlternatingMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    exact mul_assoc z (a v) w

def wedge (a : Form E ℂ (Fin p)) (b : Form E ℂ (Fin q)) : Form E ℂ (Fin (p+q)) :=
  reindex finSumFinEquiv (ExteriorPairing.wedge a (dualize b))

theorem wedge_apply (a : Form E ℂ (Fin p)) (b : Form E ℂ (Fin q)) (v : Fin (p+q) → E) :
    wedge a b v=∑ σ : Perm.ModSumCongr (Fin p) (Fin q),σ.out.sign •
      (b (fun j ↦ v (finSumFinEquiv (σ.out (Sum.inr j))))*
        a (fun i ↦ v (finSumFinEquiv (σ.out (Sum.inl i))))) := by
  change ExteriorPairing.wedgeAlgebraic a (dualize b) (v ∘ finSumFinEquiv)=_
  rw [← coefficient_eq_wedge]
  simp only [coefficient,sum_apply,smul_apply,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.apply_apply,evaluate,Function.comp_apply]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem wedge_pullback (L : V →L[ℝ] E) (a : Form E ℂ (Fin p)) (b : Form E ℂ (Fin q)) :
    wedge (a.compContinuousLinearMap L) (b.compContinuousLinearMap L)=
      (wedge a b).compContinuousLinearMap L := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [wedge_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

variable [FiniteDimensional ℝ E]

def dualizeCLM : Form E ℂ (Fin q) →L[ℂ] Form E (ℂ →L[ℂ] ℂ) (Fin q) := by
  letI := finiteDimensional_form (E := E) (F := ℂ) (κ := Fin q)
  exact (dualizeLM (E := E) (q := q)).toContinuousLinearMap

def reindexCLM : Form E ℂ (Fin p ⊕ Fin q) →L[ℂ] Form E ℂ (Fin (p+q)) := by
  letI := finiteDimensional_form (E := E) (F := ℂ) (κ := Fin p ⊕ Fin q)
  exact (reindexLM finSumFinEquiv).toContinuousLinearMap

def wedgeCLM : Form E ℂ (Fin p) →L[ℂ] Form E ℂ (Fin q) →L[ℂ] Form E ℂ (Fin (p+q)) :=
  ((reindexCLM (E := E)).postcomp (Form E ℂ (Fin q))).comp
    ((ExteriorPairing.wedgeCLM (E := E) (F := ℂ)).bilinearComp
      (ContinuousLinearMap.id ℂ _) dualizeCLM)

theorem wedgeCLM_apply (a : Form E ℂ (Fin p)) (b : Form E ℂ (Fin q)) :
    wedgeCLM a b=wedge a b := rfl

def wedgeRealCLM : Form E ℂ (Fin p) →L[ℝ] Form E ℂ (Fin q) →L[ℝ] Form E ℂ (Fin (p+q)) :=
  (ContinuousLinearMap.restrictScalarsL ℂ (Form E ℂ (Fin q)) (Form E ℂ (Fin (p+q))) ℝ ℝ).comp
    ((wedgeCLM (E := E)).restrictScalars ℝ)

theorem wedge_smooth {U : Set E} (a : E → Form E ℂ (Fin p)) (b : E → Form E ℂ (Fin q))
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun x ↦ wedge (a x) (b x)) U := by
  change ContDiffOn ℝ ∞ (fun x ↦ wedgeRealCLM (a x) (b x)) U
  exact ((wedgeRealCLM (E := E)).contDiff.comp_contDiffOn ha).clm_apply hb

end ANNS.ScalarExteriorProduct
