module

public import ANNS.ChapterI.ExteriorTestDerivative
public import ANNS.ChapterI.ExteriorProductOne
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # I.8.60: exterior multiplication and contraction on actual forms

For arbitrary normed coefficients, the genuine alternating sum and genuine
contraction satisfy i_v epsilon_xi + epsilon_xi i_v = xi(v) id.
Both operators are continuous and complex linear. Degree zero is handled
separately, without a natural-number predecessor convention.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Function ContinuousAlternatingMap

namespace ANNS.ExteriorSymbol

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def wedge (ξ : E →L[ℝ] ℝ) {p : ℕ} (a : E [⋀^Fin p]→L[ℝ] F) : E [⋀^Fin (p+1)]→L[ℝ] F :=
  alternatizeUncurryFin (ξ.smulRight a)

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem wedge_apply (ξ : E →L[ℝ] ℝ) {p : ℕ} (a : E [⋀^Fin p]→L[ℝ] F) (v : Fin (p+1) → E) :
    wedge ξ a v=∑ i : Fin (p+1),(-1 : ℤ)^i.val • (ξ (v i) • a (i.removeNth v)) :=
  alternatizeUncurryFin_apply _ _

def wedgeCLM (ξ : E →L[ℝ] ℝ) (p : ℕ) :
    (E [⋀^Fin p]→L[ℝ] F) →L[ℂ] (E [⋀^Fin (p+1)]→L[ℝ] F) where
  toFun := wedge ξ
  map_add' a b := by ext v; simp [wedge_apply,Finset.sum_add_distrib,smul_add]
  map_smul' z a := by
    ext v
    simp only [wedge_apply,ContinuousAlternatingMap.smul_apply,RingHom.id_apply,
      Finset.smul_sum,smul_comm (_ : ℝ) z,smul_comm (_ : ℤ) z]
  cont := (alternatizeUncurryFinCLM ℝ E F).continuous.comp
    ((StrongDual.smulRightL ℝ E (E [⋀^Fin p]→L[ℝ] F)) ξ).continuous

def contractionCLM (v : E) (p : ℕ) :
    (E [⋀^Fin (p+1)]→L[ℝ] F) →L[ℂ] (E [⋀^Fin p]→L[ℝ] F) where
  toFun a := a.curryLeft v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ((ContinuousLinearMap.apply ℝ (E [⋀^Fin p]→L[ℝ] F) v).comp
    (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := p)).toContinuousLinearMap).continuous

theorem contraction_apply (v : E) (p : ℕ) (a : E [⋀^Fin (p+1)]→L[ℝ] F) (w : Fin p → E) :
    contractionCLM v p a w=a (Matrix.vecCons v w) := rfl

theorem contraction_square (v : E) (p : ℕ) (a : E [⋀^Fin (p+2)]→L[ℝ] F) :
    contractionCLM v p (contractionCLM v (p+1) a)=0 := curryLeft_same a v

theorem contraction_wedge_add (ξ : E →L[ℝ] ℝ) (v : E) (p : ℕ)
    (a : E [⋀^Fin (p+1)]→L[ℝ] F) :
    contractionCLM v (p+1) (wedge ξ a)+wedge ξ (contractionCLM v p a)=ξ v • a := by
  ext w
  rw [ContinuousAlternatingMap.add_apply,contraction_apply,wedge_apply,wedge_apply,Fin.sum_univ_succ]
  have hz : (0 : Fin (p+2)).removeNth (Matrix.vecCons v w)=w := rfl
  have hs (i : Fin (p+1)) : i.succ.removeNth (Matrix.vecCons v w)=Matrix.vecCons v (i.removeNth w) :=
    Fin.cons_comp_succ_succAbove v w i
  simp only [Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero,hz,
    Fin.val_succ,Matrix.cons_val_succ,hs,pow_succ,mul_smul,neg_one_smul,
    smul_neg,Finset.sum_neg_distrib,ContinuousAlternatingMap.smul_apply,contraction_apply]
  abel

theorem contraction_wedge_zero (ξ : E →L[ℝ] ℝ) (v : E)
    (a : E [⋀^Fin 0]→L[ℝ] F) : contractionCLM v 0 (wedge ξ a)=ξ v • a := by
  ext w
  rw [contraction_apply,wedge_apply,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero,add_zero,Fin.val_zero,pow_zero,one_smul,
    Matrix.cons_val_zero,ContinuousAlternatingMap.smul_apply]
  congr 2

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem wedge_square (ξ : E →L[ℝ] ℝ) {p : ℕ} (a : E [⋀^Fin p]→L[ℝ] F) :
    wedge ξ (wedge ξ a)=0 := by
  have he : ξ.smulRight (wedge ξ a)=
      (alternatizeUncurryFinCLM ℝ E F).comp (ξ.smulRight (ξ.smulRight a)) := by
    ext v w
    change ξ v • alternatizeUncurryFin (ξ.smulRight a) w=
      alternatizeUncurryFin (ξ v • ξ.smulRight a) w
    rw [alternatizeUncurryFin_smul,ContinuousAlternatingMap.smul_apply]
  change alternatizeUncurryFin (ξ.smulRight (wedge ξ a))=0
  rw [he]
  apply alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
  intro x y
  exact smul_comm (ξ x) (ξ y) a

end ANNS.ExteriorSymbol
