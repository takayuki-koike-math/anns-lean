module

public import ANNSUedaBridge.CohomologyModule

/-! # ANNS IV.6.13. Naturality of the module action under maps of coefficients. -/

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

variable (f : ∀ p,E p →+ B p)
    (hf : ∀ {U : Opens Y} {a : (q : U) → E q.val}, P.pred a →
      Q.pred (fun q => f q.val (a q)))
    (hs : ∀ p (z : ℂ) (a : E p),f p (s.value p z * a) = t.value p z * f p a)

include hf hs

theorem commutes (z : ℂ) :
    s.act z ≫ P.map Q f hf = P.map Q f hf ≫ t.act z := by
  ext U a
  exact Subtype.ext (funext (fun p => hs p.val z (a.val p)))

theorem natural (z : ℂ) (x : P.HOne) :
    P.induce Q f hf (s.onH z x) = t.onH z (P.induce Q f hf x) := by
  unfold onH induce
  rw [← Sheaf.H.map_comp_apply,commutes s t f hf hs,Sheaf.H.map_comp_apply]

end Scalar
end Coeff

end
end ANNS.ChapterIV.GermCohomology
