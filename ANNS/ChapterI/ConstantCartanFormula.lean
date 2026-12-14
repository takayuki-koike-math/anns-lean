module

public import ANNS.ChapterI.SmoothFormPullback
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! # Cartan's formula for a constant vector field

This is an identity for mathlib's actual exterior derivative and interior
multiplication. The alternating signs are proved for arbitrary degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function ContinuousAlternatingMap
open scoped ContDiff

namespace ANNS.FormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

def interior (v : E) : (E [⋀^Fin (p+1)]→L[ℝ] F) →L[ℝ] (E [⋀^Fin p]→L[ℝ] F) :=
  (ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap).flip v

theorem interior_apply (v : E) (η : E [⋀^Fin (p+1)]→L[ℝ] F) :
    interior v η=η.curryLeft v := rfl

theorem interior_alternation (A : E →L[ℝ] (E [⋀^Fin (p+1)]→L[ℝ] F)) (v : E) :
    interior v (alternatizeUncurryFin A)+alternatizeUncurryFin ((interior v).comp A)=A v := by
  ext w
  simp only [ContinuousAlternatingMap.add_apply,interior_apply,curryLeft_apply_apply,alternatizeUncurryFin_apply,
    ContinuousLinearMap.comp_apply]
  rw [Fin.sum_univ_succ]
  have hr (i : Fin (p+1)) : i.succ.removeNth (Matrix.vecCons v w)=
      Matrix.vecCons v (i.removeNth w) := Fin.cons_comp_succ_succAbove v w i
  simp [pow_succ,Finset.sum_neg_distrib,hr]

theorem cartan_constant {η : E → E [⋀^Fin (p+1)]→L[ℝ] F} {x : E}
    (hη : DifferentiableAt ℝ η x) (v : E) :
    interior v (extDeriv η x)+extDeriv (fun y ↦ interior v (η y)) x=fderiv ℝ η x v := by
  have hd : fderiv ℝ (fun y ↦ interior v (η y)) x=(interior v).comp (fderiv ℝ η x) := by
    simpa only [Function.comp_def] using
      ((interior (F := F) (p := p) v).hasFDerivAt.comp x hη.hasFDerivAt).fderiv
  rw [extDeriv,extDeriv,hd]
  exact interior_alternation _ _

end ANNS.FormHomotopy
