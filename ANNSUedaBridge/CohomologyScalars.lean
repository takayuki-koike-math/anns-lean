module

public import ANNSUedaBridge.GermClasses
public import Mathlib.Basic.Complex.Basic

/-! # ANNS IV.6.13. Scalar multiplication on sheaves of germs. -/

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

structure Scalar (P : Coeff E) where
  value : ∀ p, ℂ →+* E p
  regular : ∀ (z : ℂ) {U : Opens Y} {a : ∀ p : U,E p.val}, P.pred a →
    P.pred (U := U) (fun p => value p.val z * a p)

namespace Scalar
variable {P : Coeff E} {Q : Coeff B} (s : Scalar P) (t : Scalar Q)

def act (z : ℂ) : P.sheaf ⟶ P.sheaf :=
  P.map P (fun p => AddMonoidHom.mulLeft (s.value p z)) (s.regular z)

theorem act_one : s.act 1 = 𝟙 P.sheaf := by
  ext U a
  apply Subtype.ext
  funext p
  change s.value p.val 1 * a.val p = a.val p
  rw [map_one,one_mul]

theorem act_add (z w : ℂ) : s.act (z+w) = s.act z + s.act w := by
  ext U a
  apply Subtype.ext
  funext p
  change s.value p.val (z+w) * a.val p = s.value p.val z * a.val p + s.value p.val w * a.val p
  rw [map_add,add_mul]

theorem act_mul (z w : ℂ) : s.act (z*w) = s.act w ≫ s.act z := by
  ext U a
  apply Subtype.ext
  funext p
  change s.value p.val (z*w) * a.val p = s.value p.val z * (s.value p.val w * a.val p)
  rw [map_mul,mul_assoc]

end Scalar
end Coeff

end
end ANNS.ChapterIV.GermCohomology
