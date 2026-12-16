module

public import ANNS.ChapterII.AnnulusBoundaryFunctions

/-! # Exercise II.2. The integral character and the winding on every based loop

The normalization of this character is fixed by Čech evaluation on the
positive loop. The radial equivalence then determines its values on all loops.
-/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
namespace ANNS.ChapterII.AnnularExponential

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

abbrev Characters := Additive (Pi1 domain origin) →+ ℤ

def pairing : ZH →+ Characters where
  toFun z := {
    toFun a := (annulusWinding a.toMul).toAdd * positive z
    map_zero' := by simp
    map_add' a b := by simp [add_mul] }
  map_zero' := by ext a; simp
  map_add' z w := by ext a; simp [mul_add]

theorem pairing_positive (z : ZH) :
    pairing z (Additive.ofMul (loopClass positiveLoop)) = positive z := by
  change (annulusWinding (loopClass positiveLoop)).toAdd * positive z = _
  rw [positiveLoop_winding,one_mul]

theorem character_ext (χ ψ : Characters)
    (h : χ (Additive.ofMul (loopClass positiveLoop)) = ψ (Additive.ofMul (loopClass positiveLoop))) :
    χ = ψ := by
  apply AddMonoidHom.ext
  intro a
  have e : a = (annulusWinding a.toMul).toAdd • Additive.ofMul (loopClass positiveLoop) :=
    congrArg Additive.ofMul (positiveLoop_generates a.toMul)
  rw [e,map_zsmul,map_zsmul,h]

def integralCharacter : ZH ≃+ Characters := AddEquiv.ofBijective pairing (by
  constructor
  · intro z w h
    apply positive.injective
    rw [← pairing_positive,h,pairing_positive]
  · intro χ
    refine ⟨positive.symm (χ (Additive.ofMul (loopClass positiveLoop))),character_ext _ _ ?_⟩
    rw [pairing_positive,AddEquiv.apply_symm_apply])

def phaseLoop (f : C(domain,ℂˣ)) (p : Path origin origin) : Path (1 : Circle) 1 :=
  basedPhase (f.comp p.toContinuousMap) (congrArg f (p.target.trans p.source.symm))

def basedMap (f : C(domain,ℂˣ)) : C(domain,Circle) :=
  ⟨fun z ↦ phase (f z) / phase (f origin),(phase_continuous.comp f.continuous).div' continuous_const⟩

theorem basedMap_origin (f : C(domain,ℂˣ)) : basedMap f origin = 1 := div_self' _

def phaseInduced (f : C(domain,ℂˣ)) : Pi1 domain origin →* Pi1 Circle 1 :=
  (FundamentalGroup.mapOfEq (basedMap f) (basedMap_origin f)).op

theorem phaseInduced_loop (f : C(domain,ℂˣ)) (p : Path origin origin) :
    phaseInduced f (loopClass p) = loopClass (phaseLoop f p) := by
  change MulOpposite.op (FundamentalGroup.mapOfEq (basedMap f) (basedMap_origin f)
    (FundamentalGroup.fromPath ⟦p⟧)) = _
  rw [FundamentalGroup.mapOfEq_apply]
  change loopClass ((p.map (basedMap f).continuous).cast (basedMap_origin f).symm
    (basedMap_origin f).symm) = _
  apply congrArg loopClass
  apply Path.ext
  funext t
  change phase (f (p t)) / phase (f origin) = phase (f (p t)) / phase (f (p 0))
  rw [p.source]

theorem phaseInduced_wind (f : C(domain,ℂˣ)) (a : Pi1 domain origin) :
    winding (phaseInduced f a) = (annulusWinding a).toAdd * wind f := by
  have e : windingIso (phaseInduced f (loopClass positiveLoop)) = Multiplicative.ofAdd (wind f) := by
    rw [phaseInduced_loop]
    rfl
  conv_lhs => rw [positiveLoop_generates a]
  unfold winding
  rw [map_zpow,map_zpow,e]
  simp

theorem exercise_II_2_i_loop (f : HU) (p : Path origin origin) :
    integralCharacter (delta f) (Additive.ofMul (loopClass p)) =
      -winding (loopClass (phaseLoop (holomorphicMap f) p)) := by
  change (annulusWinding (loopClass p)).toAdd * positive (delta f) = _
  rw [← phaseInduced_loop,phaseInduced_wind,exercise_II_2_i,mul_neg]
  rfl

end ANNS.ChapterII.AnnularExponential
