module

public import ANNSUedaBridge.TraceMap

/-! # ANNS IV.6.9. The actual inverse-image sheaf and its effect on sections. -/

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

open TopCat.Presheaf
open ANNS.ChapterII.OrderedCech.Comparison.Trace
variable {X : TopCat.{0}} {Z : Set X} {E : Z → Type} [∀ p, AddCommGroup (E p)]
    {F : AbSheaf X} {P : Coeff E}

namespace Realization
variable (D : Realization F P) {U V : Opens X} {W : Opens (TopCat.of Z)}

theorem monic : Mono D.comparison := by
  constructor
  intro G a b e
  ext : 2
  funext T
  apply ConcreteCategory.hom_ext
  intro s
  apply D.section_injective T.unop
  exact congrArg (fun f : G ⟶ P.sheaf => f.hom.app T s) e

theorem epic : Epi D.comparison := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi D.comparison).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff D.comparison.hom).mpr
  intro W f p hp
  obtain ⟨U,hp',h,b,hb⟩ := D.near f ⟨p,hp⟩
  refine ⟨tr Z U,h,⟨onSec Z F U b,?_⟩,hp'⟩
  exact (D.comparison_onSec b).trans (Subtype.ext (funext hb))

def iso : Trace.inv Z F ≅ P.sheaf := by
  have := D.monic
  have := D.epic
  have := isIso_of_mono_of_epi D.comparison
  exact asIso D.comparison

theorem iso_onSec (a : S F.obj U) :
    D.iso.hom.hom.app (op (tr Z U)) (onSec Z F U a) = D.trace U a :=
  D.comparison_onSec a

theorem inverse_onSec (a : S F.obj U) :
    D.iso.inv.hom.app (op (tr Z U)) (D.trace U a) = onSec Z F U a := by
  rw [← D.iso_onSec]
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => f.hom.app (op (tr Z U))) D.iso.hom_inv_id) (onSec Z F U a)

end Realization

end
end ANNS.ChapterIV.GermCohomology
