module

public import ANNS.ChapterI.ExteriorContractionSymbol

/-! # Cartan's formula for constant vector fields and actual differential forms

All derivatives and contractions are the concrete continuous alternating-map
operators. The constant-vector Lie derivative is the Frechet directional
derivative. Its commutation with d follows from mathlib's symmetry theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open ContinuousAlternatingMap
open scoped ContDiff

namespace ANNS.ExteriorSymbol

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

theorem contraction_alternation_add (v : E) (p : ℕ)
    (L : E →L[ℝ] E [⋀^Fin (p+1)]→L[ℝ] F) :
    contractionCLM v (p+1) (alternatizeUncurryFin L)+
      alternatizeUncurryFin (((contractionCLM (F := F) v p).restrictScalars ℝ).comp L)=L v := by
  ext w
  rw [ContinuousAlternatingMap.add_apply,contraction_apply,
    alternatizeUncurryFin_apply,alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  have hz : (0 : Fin (p+2)).removeNth (Matrix.vecCons v w)=w := rfl
  have hs (i : Fin (p+1)) : i.succ.removeNth (Matrix.vecCons v w)=Matrix.vecCons v (i.removeNth w) :=
    Fin.cons_comp_succ_succAbove v w i
  simp only [Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero,hz,
    Fin.val_succ,Matrix.cons_val_succ,hs,pow_succ,mul_smul,neg_one_smul,
    smul_neg,Finset.sum_neg_distrib,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars',contraction_apply]
  abel

theorem contraction_alternation_zero (v : E)
    (L : E →L[ℝ] E [⋀^Fin 0]→L[ℝ] F) :
    contractionCLM v 0 (alternatizeUncurryFin L)=L v := by
  ext w
  rw [contraction_apply,alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero,add_zero,Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero]
  congr 1

theorem cartan_constant (v : E) (p : ℕ)
    {a : E → E [⋀^Fin (p+1)]→L[ℝ] F} {x : E} (ha : DifferentiableAt ℝ a x) :
    contractionCLM v (p+1) (extDeriv a x)+
      extDeriv (fun y ↦ contractionCLM v p (a y)) x=fderiv ℝ a x v := by
  have hd : fderiv ℝ (fun y ↦ contractionCLM v p (a y)) x=
      ((contractionCLM (F := F) v p).restrictScalars ℝ).comp (fderiv ℝ a x) :=
    (((contractionCLM (F := F) v p).restrictScalars ℝ).hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  simp only [extDeriv,hd]
  exact contraction_alternation_add v p _

theorem cartan_constant_zero (v : E) (a : E → E [⋀^Fin 0]→L[ℝ] F) (x : E) :
    contractionCLM v 0 (extDeriv a x)=fderiv ℝ a x v :=
  contraction_alternation_zero v _

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem extDeriv_directional (v : E) {p : ℕ}
    {a : E → E [⋀^Fin p]→L[ℝ] F} {x : E} (ha : ContDiffAt ℝ 2 a x) :
    extDeriv (fun y ↦ fderiv ℝ a y v) x=fderiv ℝ (extDeriv a) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ a) x :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (extDeriv a) x=
      (alternatizeUncurryFinCLM ℝ E F).comp (fderiv ℝ (fderiv ℝ a) x) := by
    change fderiv ℝ ((alternatizeUncurryFinCLM ℝ E F) ∘ fderiv ℝ a) x= _
    exact (alternatizeUncurryFinCLM ℝ E F (n := p)).fderiv_comp_left
      (𝕜 := ℝ) (E := E) (f := fderiv ℝ a) hd
  have hv : fderiv ℝ (fun y ↦ fderiv ℝ a y v) x=
      (ContinuousLinearMap.apply ℝ (E [⋀^Fin p]→L[ℝ] F) v).comp (fderiv ℝ (fderiv ℝ a) x) := by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ (E [⋀^Fin p]→L[ℝ] F) v) ∘ fderiv ℝ a) x= _
    exact (ContinuousLinearMap.apply ℝ (E [⋀^Fin p]→L[ℝ] F) v).fderiv_comp_left
      (𝕜 := ℝ) (E := E) (f := fderiv ℝ a) hd
  rw [extDeriv,hv,he]
  change alternatizeUncurryFin (_)=alternatizeUncurryFin (_)
  congr 1
  apply ContinuousLinearMap.ext
  intro w
  exact ha.isSymmSndFDerivAt (by simp) w v

end ANNS.ExteriorSymbol
