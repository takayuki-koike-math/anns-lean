module

public import ANNS.ChapterII.HomExtCech
public import ANNS.ChapterII.ExtensionQuotient
public import ANNS.ChapterII.FreeExactKernel
public import ANNS.ChapterII.SplittingClassSolutions

/-! # ANNS II.3.47, II.3.61, II.3.108. All H¹ classes occur. Equality is isomorphism over the specified ends. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.HomExt

open Modules InternalHom SheafModules
open OrderedCech OrderedCech.Comparison CategoryTheory.Abelian
attribute [local instance] ANNS.ChapterII.sections_additive has_ext enough
universe u
variable {X : RingedSpace.{u}} {L M N P : Modules.Mod X}
    {C : ShortComplex (Modules.Mod X)} {n : ℕ} (hm : FiniteLocallyFree M)

open Obstruction SplittingClass YonedaExtension
variable (E D : Row M N)

def classification (N : Modules.Mod X) : Row.Classes M N ≃ SplittingClass.H M N :=
  (Row.classification M N).trans (derived hm N 1).toEquiv

def classificationCech (N : Modules.Mod X) : Row.Classes M N ≃ Global (ab (homSheaf M N)) 1 :=
  (Row.classification M N).trans (cech hm N).toEquiv

theorem classification_apply :
    classification hm N E.ofRow = classOf E.short hm :=
  derived_extClass E.short hm

theorem class_eq :
    classOf E.short hm = classOf D.short hm ↔ E.Equivalent D := by
  rw [← classification_apply,← classification_apply,(classification hm N).injective.eq_iff,
    Row.ofRow_eq]

theorem classification_formula {ι : Type u} {U : ι → Opens X} (hu : iSup U = ⊤)
    (b : Lifts E.sc (𝟙 M) U) :
    classificationCech hm N E.ofRow =
      leg (ab (homSheaf M N)).obj 1 hu (b.rep E.short hm).classOf :=
  cech_extClass E.short hm hu b

theorem realization (x : SplittingClass.H M N) :
    ∃ E : Row M N, classOf E.short hm = x ∧
      (FiniteLocallyFree N → FiniteLocallyFree E.middle) := by
  obtain ⟨q,hq⟩ := (classification hm N).surjective x
  obtain ⟨E,rfl⟩ := Quotient.exists_rep q
  exact ⟨E,(classification_apply hm E).symm.trans hq,
    fun hn ↦ FreeGerms.Sequence.finiteLocallyFree E.short hn hm⟩

include hm in
theorem split_all_iff :
    (∀ E : Row M N, Nonempty E.sc.Splitting) ↔ Subsingleton (SplittingClass.H M N) := by
  constructor
  · intro he
    refine subsingleton_of_forall_eq 0 ?_
    intro x
    obtain ⟨E,rfl,_⟩ := realization hm x
    exact (split_iff E.short hm).mpr (he E)
  · intro hz E
    exact (split_iff E.short hm).mp (hz.elim _ _)

end ANNS.ChapterII.Ringed.HomExt
