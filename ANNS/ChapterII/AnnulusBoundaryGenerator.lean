module

public import ANNS.ChapterII.AnnulusBoundaryExercise
public import ANNS.ChapterI.HurewiczCycles

/-! # Exercise II.2. The radial deformation and the positive generator of π₁ -/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
namespace ANNS.ChapterII.AnnularExponential

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

def inner : C(Circle,domain) := ⟨includeCircle,continuous_subtypeVal.subtype_mk _⟩

def project : C(domain,Circle) :=
  ⟨phase ∘ coordinateUnit,phase_continuous.comp coordinateUnit.continuous⟩

theorem project_inner (z : Circle) : project (inner z) = z := by
  apply Circle.ext
  change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = (z : ℂ)
  rw [Circle.norm_coe,Complex.ofReal_one,div_one]

theorem radial_fixed (t : I) (z : Circle) : radial (t,inner z) = inner z := by
  apply Subtype.ext
  change (project (inner z) : ℂ) * ((1 - t.val + t.val * ‖(z : ℂ)‖ : ℝ) : ℂ) = (z : ℂ)
  rw [project_inner,Circle.norm_coe,mul_one,sub_add_cancel,Complex.ofReal_one,mul_one]

def radialEquiv : ContinuousMap.HomotopyEquiv domain Circle where
  toFun := project
  invFun := inner
  left_inv := ⟨⟨radial,radial_zero,radial_one⟩⟩
  right_inv := by
    rw [show project.comp inner = ContinuousMap.id Circle from ContinuousMap.ext project_inner]

abbrev origin : domain := inner 1

def projectLoop (p : Path origin origin) : Path (1 : Circle) 1 :=
  (p.map project.continuous).cast (project_inner 1).symm (project_inner 1).symm

def ontoLoop : Pi1 domain origin →* Pi1 Circle 1 :=
  (FundamentalGroup.mapOfEq project (project_inner 1)).op

theorem ontoLoop_apply (p : Path origin origin) :
    ontoLoop (loopClass p) = loopClass (projectLoop p) := by
  change MulOpposite.op (FundamentalGroup.mapOfEq project (project_inner 1)
    (FundamentalGroup.fromPath ⟦p⟧)) = _
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

def loopDeformation (p : Path origin origin) :
    ((projectLoop p).map inner.continuous).Homotopy p where
  toFun x := radial (x.1,p x.2)
  continuous_toFun := radial.continuous.comp
    (continuous_fst.prodMk (p.continuous.comp continuous_snd))
  map_zero_left x := radial_zero (p x)
  map_one_left x := radial_one (p x)
  prop' t x hx := by
    have hp : p x = origin := by
      rcases hx with h | h
      · rw [h,p.source]
      · rw [Set.mem_singleton_iff] at h
        rw [h,p.target]
    change radial (t,p x) = inner (project (p x))
    rw [hp,radial_fixed,project_inner]

theorem project_left (a : Pi1 Circle 1) : ontoLoop (induced inner 1 a) = a := by
  obtain ⟨p,rfl⟩ := Hurewicz.loop_surjective _ a
  rw [induced_loopClass,ontoLoop_apply]
  apply congrArg loopClass
  exact Path.ext (funext fun t ↦ project_inner (p t))

theorem project_right (a : Pi1 domain origin) : induced inner 1 (ontoLoop a) = a := by
  obtain ⟨p,rfl⟩ := Hurewicz.loop_surjective _ a
  rw [ontoLoop_apply,induced_loopClass]
  exact congrArg (fun v ↦ MulOpposite.op (FundamentalGroup.fromPath v))
    (Quotient.sound (show ((projectLoop p).map inner.continuous).Homotopic p from ⟨loopDeformation p⟩))

def annulusWinding : Pi1 domain origin ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective ontoLoop ⟨Function.LeftInverse.injective project_right,
    Function.RightInverse.surjective project_left⟩).trans windingIso

def positiveLoop : Path origin origin := generator.map inner.continuous

theorem positiveLoop_apply (t : I) : positiveLoop t = traverse t := rfl

theorem positiveLoop_winding : (annulusWinding (loopClass positiveLoop)).toAdd = 1 := by
  change winding (ontoLoop (induced inner 1 (loopClass generator))) = 1
  rw [project_left,generator_winding]

theorem positiveLoop_generates (a : Pi1 domain origin) :
    a = loopClass positiveLoop ^ (annulusWinding a).toAdd := by
  apply annulusWinding.injective
  have h : annulusWinding (loopClass positiveLoop) = Multiplicative.ofAdd (1 : ℤ) :=
    congrArg Multiplicative.ofAdd positiveLoop_winding
  rw [map_zpow,h]
  apply Multiplicative.toAdd.injective
  simp

end ANNS.ChapterII.AnnularExponential
