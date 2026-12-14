module

public import ANNS.ChapterI.CylinderFormDifferential
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # A cylinder form is determined by its horizontal and time components

The assertion is proved by extending equality from an actual product basis.
Alternation eliminates repeated time directions; the single remaining time
slot is moved to the first position with mathlib's exact permutation sign.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function ContinuousAlternatingMap

namespace ANNS.FormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

def horizontalLift : (E [⋀^Fin p]→L[ℝ] F) →L[ℝ] ((ℝ × E) [⋀^Fin p]→L[ℝ] F) :=
  compContinuousLinearMapCLM (ContinuousLinearMap.snd ℝ ℝ E)

theorem horizontal_horizontalLift (a : E [⋀^Fin p]→L[ℝ] F) :
    horizontal (horizontalLift a)=a := by ext v; rfl

def timeWedge : (E [⋀^Fin p]→L[ℝ] F) →L[ℝ] ((ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) :=
  (alternatizeUncurryFinCLM ℝ (ℝ × E) F).comp
    ((StrongDual.smulRightL ℝ (ℝ × E) ((ℝ × E) [⋀^Fin p]→L[ℝ] F)
      (ContinuousLinearMap.fst ℝ ℝ E)).comp horizontalLift)

theorem timeWedge_apply (a : E [⋀^Fin p]→L[ℝ] F) (v : Fin (p+1) → ℝ × E) :
    timeWedge a v=∑ i,((-1 : ℤ)^i.val) • ((v i).1 • a (fun j ↦ (v (i.succAbove j)).2)) := by
  change alternatizeUncurryFin ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (horizontalLift a)) v=_
  rw [alternatizeUncurryFin_apply]
  rfl

theorem horizontal_timeWedge (a : E [⋀^Fin p]→L[ℝ] F) : horizontal (timeWedge a)=0 := by
  ext v
  simp [horizontal_apply,timeWedge_apply]

theorem timeContraction_timeWedge (a : E [⋀^Fin p]→L[ℝ] F) : timeContraction (timeWedge a)=a := by
  ext v
  change timeWedge a (Matrix.vecCons (1,0) (fun j ↦ (0,v j)))=a v
  rw [timeWedge_apply,Fin.sum_univ_succ]
  simp

theorem timeContraction_horizontalLift (a : E [⋀^Fin (p+1)]→L[ℝ] F) :
    timeContraction (horizontalLift a)=0 := by
  ext v
  change a (fun i ↦ (Matrix.vecCons ((1 : ℝ),(0 : E)) (fun j ↦ ((0 : ℝ),v j)) i).2)=0
  exact a.map_coord_zero 0 (by simp)

theorem cylinder_form_ext {a b : (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F}
    (hh : horizontal a=horizontal b) (ht : timeContraction a=timeContraction b) : a=b := by
  classical
  let e := (Module.Basis.singleton Unit ℝ).prod (Module.Basis.ofVectorSpace ℝ E)
  have he : a.toAlternatingMap=b.toAlternatingMap := by
    apply e.ext_alternating
    intro i hi
    let w := e ∘ i
    by_cases hj : ∃ j,i j=Sum.inl ()
    · obtain ⟨j,hj⟩ := hj
      have hwj : w j=(1,0) := by simp [w,e,hj]
      have hw (k : Fin (p+1)) (hk : k ≠ j) : (w k).1=0 := by
        cases hk' : i k with
        | inl u =>
          exfalso
          apply hk
          apply hi
          simp only [hk',hj]
        | inr v => simp [w,e,hk']
      have hwr : j.removeNth w=(fun k ↦ (0,(w (j.succAbove k)).2)) := by
        funext k
        exact Prod.ext (hw _ (Fin.succAbove_ne j k)) rfl
      have ha := AlternatingMap.neg_one_pow_smul_map_insertNth a.toAlternatingMap j (w j) (j.removeNth w)
      have hb := AlternatingMap.neg_one_pow_smul_map_insertNth b.toAlternatingMap j (w j) (j.removeNth w)
      simp only [Fin.insertNth_self_removeNth] at ha hb
      have hc : a.toAlternatingMap (Matrix.vecCons (w j) (j.removeNth w))=
          b.toAlternatingMap (Matrix.vecCons (w j) (j.removeNth w)) := by
        rw [hwj,hwr]
        exact congrArg (fun c : E [⋀^Fin p]→L[ℝ] F ↦ c (fun k ↦ (w (j.succAbove k)).2)) ht
      have hs := congrArg (fun z : F ↦ ((-1 : ℤ)^j.val) • z) (ha.trans (hc.trans hb.symm))
      simpa only [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,w,Function.comp_def] using hs
    · have hw (k : Fin (p+1)) : (w k).1=0 := by
        cases hk : i k with
        | inl u => exact False.elim (hj ⟨k,by simp only [hk]⟩)
        | inr v => simp [w,e,hk]
      have hw' : w=(fun k ↦ (0,(w k).2)) := funext (fun k ↦ Prod.ext (hw k) rfl)
      change a.toAlternatingMap w=b.toAlternatingMap w
      rw [hw']
      exact congrArg (fun c : E [⋀^Fin (p+1)]→L[ℝ] F ↦ c (fun k ↦ (w k).2)) hh
  ext v
  exact congrArg (fun c ↦ c v) he

theorem cylinder_form_decomposition (a : (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) :
    a=horizontalLift (horizontal a)+timeWedge (timeContraction a) := by
  apply cylinder_form_ext
  · rw [map_add,horizontal_horizontalLift,horizontal_timeWedge,add_zero]
  · rw [map_add,timeContraction_horizontalLift,timeContraction_timeWedge,zero_add]

end ANNS.FormHomotopy
