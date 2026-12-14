module

public import ANNS.ChapterI.ExteriorDerivativeSymbol
public import ANNS.ChapterI.HodgeSymbolAlgebra
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Actual exterior derivatives and coordinate codifferentials

The exterior derivative is expanded in any finite basis. The coordinate
codifferential is the negative sum of contractions of directional derivatives;
its multiplier commutator is proved, not included as operator data.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ContinuousAlternatingMap Module
open scoped Classical

namespace ANNS.ExteriorSymbol

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def coordinateCovector (b : Basis ι ℝ E) (i : ι) : E →L[ℝ] ℝ :=
  (b.coord i).toContinuousLinearMap

omit [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem coordinateCovector_apply (b : Basis ι ℝ E) (i : ι) (v : E) :
    coordinateCovector b i v=b.repr v i := rfl

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem linearMap_coordinate_expansion (b : Basis ι ℝ E) (L : E →L[ℝ] F) :
    L=∑ i,(coordinateCovector b i).smulRight (L (b i)) := by
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg L (b.sum_repr v)
  simpa only [_root_.map_sum,map_smul,_root_.sum_apply,
    ContinuousLinearMap.smulRight_apply,coordinateCovector_apply] using h.symm

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem extDeriv_coordinate (b : Basis ι ℝ E) {p : ℕ}
    (a : E → E [⋀^Fin p]→L[ℝ] F) (x : E) :
    extDeriv a x=∑ i,wedge (coordinateCovector b i) (fderiv ℝ a x (b i)) := by
  unfold extDeriv
  conv_lhs => rw [linearMap_coordinate_expansion b (fderiv ℝ a x)]
  exact _root_.map_sum (alternatizeUncurryFinCLM ℝ E F) _ _

end ANNS.ExteriorSymbol

namespace ANNS.ExteriorSymbol
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def coordinateCodifferential (v : ι → E) (p : ℕ)
    (a : E → E [⋀^Fin (p+1)]→L[ℝ] F) (x : E) : E [⋀^Fin p]→L[ℝ] F :=
  -∑ i,contractionCLM (v i) p (fderiv ℝ a x (v i))

theorem contraction_sum (v : ι → E) (p : ℕ) (a : E [⋀^Fin (p+1)]→L[ℝ] F) :
    contractionCLM (∑ i,v i) p a=∑ i,contractionCLM (v i) p a :=
  _root_.map_sum a.curryLeft _ _

omit [Fintype ι] in
theorem contraction_real_smul (c : ℝ) (v : E) (p : ℕ) (a : E [⋀^Fin (p+1)]→L[ℝ] F) :
    contractionCLM (c • v) p a=c • contractionCLM v p a := a.curryLeft.map_smul c v

omit [Fintype ι] in
theorem contraction_smul_form (c : ℝ) (v : E) (p : ℕ) (a : E [⋀^Fin (p+1)]→L[ℝ] F) :
    contractionCLM v p (c • a)=c • contractionCLM v p a :=
  ((contractionCLM (F := F) v p).restrictScalars ℝ).map_smul c a

theorem coordinateCodifferential_variable_smul (v : ι → E) (p : ℕ)
    {f : E → ℝ} {a : E → E [⋀^Fin (p+1)]→L[ℝ] F} {x : E}
    (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) :
    coordinateCodifferential v p (fun y ↦ f y • a y) x=
      -contractionCLM (∑ i,fderiv ℝ f x (v i) • v i) p (a x)+
      f x • coordinateCodifferential v p a x := by
  unfold coordinateCodifferential
  rw [fderiv_fun_smul hf ha,contraction_sum]
  simp only [_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,map_add,contraction_real_smul,
    contraction_smul_form,Finset.sum_add_distrib,← Finset.smul_sum,neg_add,smul_neg]
  exact add_comm _ _

theorem coordinateCodifferential_commutator (v : ι → E) (p : ℕ)
    {f : E → ℝ} {a : E → E [⋀^Fin (p+1)]→L[ℝ] F} {x : E}
    (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) :
    coordinateCodifferential v p (fun y ↦ f y • a y) x-
      f x • coordinateCodifferential v p a x=
      -contractionCLM (∑ i,fderiv ℝ f x (v i) • v i) p (a x) := by
  rw [coordinateCodifferential_variable_smul v p hf ha,add_sub_cancel_right]

end ANNS.ExteriorSymbol
