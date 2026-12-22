module

public import ANNSUedaBridge.CohomologyScalars

/-! # ANNS IV.6.13. The genuine cohomology groups as complex vector spaces. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext

set_option maxHeartbeats 230000
set_option Elab.async false
variable {Y : Type} [TopologicalSpace Y]
    {E B : Y → Type} [∀ p, CommRing (E p)] [∀ p, CommRing (B p)]

namespace Coeff

namespace Scalar
variable {P : Coeff E} {Q : Coeff B} (s : Scalar P) (t : Scalar Q)

def onH (z : ℂ) : P.HOne →+ P.HOne := Sheaf.H.map (s.act z) 1

theorem add (z w : ℂ) (x : P.HOne) :
    s.onH (z+w) x = s.onH z x + s.onH w x := by
  rw [onH,s.act_add,Sheaf.H.map_add_apply]
  rfl

theorem mul (z w : ℂ) (x : P.HOne) :
    s.onH (z*w) x = s.onH z (s.onH w x) := by
  rw [onH,s.act_mul,Sheaf.H.map_comp_apply]
  rfl

theorem unit (x : P.HOne) : s.onH 1 x = x := by
  rw [onH,s.act_one,Sheaf.H.map_id_apply]

theorem zero (x : P.HOne) : s.onH 0 x = 0 := by
  have h := s.add 0 0 x
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[instance_reducible] def module : Module ℂ P.HOne where
  smul z x := s.onH z x
  one_smul := s.unit
  mul_smul := s.mul
  smul_zero z := map_zero (s.onH z)
  smul_add z := map_add (s.onH z)
  add_smul := s.add
  zero_smul := s.zero

end Scalar
end Coeff

end
end ANNS.ChapterIV.GermCohomology
