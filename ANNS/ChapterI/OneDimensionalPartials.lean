module

public import ANNS.ChapterI.CircleStandardCoordinates
public import ANNS.ChapterI.MultiIndexPartials
public import Mathlib.MeasureTheory.Integral.Pi

/-! # The canonical one-dimensional multiindex and ordinary derivatives

The coordinate model `Fin 1 → R` carries its usual product Lebesgue measure.
Evaluation at its unique coordinate preserves that measure, and the ANNS
canonical partials are precisely the ordinary iterated derivatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function MeasureTheory
open scoped ContDiff Classical

namespace ANNS.SmoothPartials

def oneIndex (m : ℕ) : MultiIndex 1 m := ⟨fun _ ↦ m,by simp⟩

theorem oneIndex_unique {m : ℕ} (α : MultiIndex 1 m) : α=oneIndex m := by
  apply Subtype.ext
  funext i
  have h := α.property
  simpa only [oneIndex,Fin.sum_univ_one,show i=0 from Subsingleton.elim _ _] using h

instance oneIndex_uniqueInstance (m : ℕ) : Unique (MultiIndex 1 m) where
  default := oneIndex m
  uniq := oneIndex_unique

theorem one_partial_eq_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 1 → ℝ) → F} (hf : ContDiff ℝ ∞ f) {m : ℕ} (α : MultiIndex 1 m) (t : ℝ) :
    coordinatePartial (Pi.basisFun ℝ (Fin 1)) α f (CircleStandard.coordinate.symm t)=
      iteratedDeriv m (f ∘ CircleStandard.coordinate.symm) t := by
  rw [partial_eq_iteratedFDeriv _ isOpen_univ hf.contDiffOn α (mem_univ _)]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change _=(iteratedFDeriv ℝ m (f ∘ (CircleStandard.coordinate.symm.toContinuousLinearMap :
    ℝ → (Fin 1 → ℝ))) t) (fun _ ↦ 1)
  rw [CircleStandard.coordinate.symm.toContinuousLinearMap.iteratedFDeriv_comp_right hf t (by simp)]
  change (iteratedFDeriv ℝ m f (CircleStandard.coordinate.symm t))
    ((Pi.basisFun ℝ (Fin 1)) ∘ canonicalDirections α)=
      (iteratedFDeriv ℝ m f (CircleStandard.coordinate.symm t))
        (fun _ ↦ CircleStandard.coordinate.symm 1)
  apply congrArg (iteratedFDeriv ℝ m f (CircleStandard.coordinate.symm t))
  funext i j
  simp [CircleStandard.coordinate,Pi.basisFun_apply,Subsingleton.elim (canonicalDirections α i) j]

theorem integral_one_coordinate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin 1 → ℝ) → F) :
    ∫ x,f x=∫ t : ℝ,f (CircleStandard.coordinate.symm t) := by
  exact ((volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp' f).symm

end ANNS.SmoothPartials
