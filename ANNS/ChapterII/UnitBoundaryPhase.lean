module

public import ANNS.ChapterII.UnitBoundaryPull
public import ANNS.ChapterII.ThreeArcsGenerator

/-! # ANNS Exercise II.2, II.3.86. Every continuous unit has obstruction equal to minus the pullback of the Appendix generator by its phase. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.UnitBoundary

open ANNS.LineClass ANNS.AlgebraicTopology OrderedCech OrderedCech.Comparison
open OrderedCech.TopologicalComparison OrderedCech.Comparison.BaseMap
open AnnularExponential
attribute [local instance] has_ext
variable {X Y : TopCat.{0}}

def phaseMap (g : C(X,ℂˣ)) : X ⟶ ThreeArcs.X :=
  TopCat.ofHom ⟨fun x ↦ phase (g x),phase_continuous.comp g.continuous⟩

def logNorm (g : C(X,ℂˣ)) : C(X,ℂ) where
  toFun x := (Real.log ‖(g x).val‖ : ℂ) / period
  continuous_toFun := (Complex.continuous_ofReal.comp
    ((Units.continuous_val.comp g.continuous).norm.log
      (fun x ↦ norm_ne_zero_iff.mpr (g x).ne_zero))).div_const _

def modulus (g : C(X,ℂˣ)) : C(X,ℂˣ) :=
  ⟨fun x ↦ Exp (logNorm g x),continuous_Exp.comp (logNorm g).continuous⟩

theorem modulus_val (g : C(X,ℂˣ)) (x : X) : (modulus g x).val = (‖(g x).val‖ : ℂ) := by
  change Complex.exp ((Real.log ‖(g x).val‖ : ℂ) / period * period) = _
  rw [div_mul_cancel₀ _ period_ne,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr (g x).ne_zero)]

abbrev coordCircle : C(Circle,ℂˣ) := (holomorphicMap coordinate).comp inner

theorem factor (g : C(X,ℂˣ)) :
    g = coordCircle.comp (phaseMap g).hom * modulus g := by
  apply ContinuousMap.ext
  intro x
  apply Units.ext
  change (g x).val = ((g x).val / (‖(g x).val‖ : ℂ)) * (modulus g x).val
  rw [modulus_val,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (g x).ne_zero))]

theorem circle :
    δ (X := ThreeArcs.X) coordCircle = -ThreeArcs.generatorClass := by
  exact (pull ThreeArcs.innerMap (holomorphicMap coordinate)).symm.trans
    ((congrArg (pullConstant ThreeArcs.innerMap ℤ 1) (holomorphic coordinate)).trans
      ThreeArcs.inner_coordinate)

theorem universal (g : C(X,ℂˣ)) :
    δ g = -pullConstant (phaseMap g) ℤ 1 ThreeArcs.generatorClass := by
  conv_lhs => rw [factor g]
  rw [mul,(zero_iff (modulus g)).mpr ⟨logNorm g,fun _ ↦ rfl⟩,add_zero]
  exact (pull (phaseMap g) coordCircle).symm.trans
    ((congrArg (pullConstant (phaseMap g) ℤ 1) circle).trans (map_neg _ _))

theorem exercise_II_2_pull (f : HU) :
    delta f = -pullConstant (phaseMap (X := AnnularExponential.base) (holomorphicMap f)) ℤ 1
      ThreeArcs.generatorClass :=
  (holomorphic f).symm.trans (universal _)

end ANNS.ChapterII.UnitBoundary
