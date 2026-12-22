module

public import ANNS.ChapterIII.BumpComparison
public import ANNS.ChapterIII.BumpRestriction

/-! # ANNS III.2.159. Canonical restriction on the right derived functor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1580000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping

open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open Oka.Grauert Oka.Stein Set
open ANNS.ChapterIII.SectionTopology
attribute [local instance] has_ext
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {U V W T : Opens X} {n : ℕ} {ι κ : Type}
open Oka.Grauert.AnalyticSpace Oka.Grauert.Serre
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre
open ANNS.ChapterII.Underlying
open ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
open scoped ANNS.ChapterIII.SectionTopology
open scoped ANNS.ChapterIII.SectionTopology.Cech
open Oka.Transfer

/-- Restriction for II.3.61 cohomology on the two restricted ringed spaces.
    Both comparisons are canonical and independent of any cover. -/
def restrictDerived (M : SheafOfModules.{0} X.R) (i : U ≤ V) (q : ℕ) :
    atOpen (X := X) M V q →+ atOpen (X := X) M U q :=
  (toDerived (X := X) M U q).toAddMonoidHom.comp <|
    ((restrictCoh (underlying (X := X) M) i q).hom).comp
      (toDerived (X := X) M V q).symm.toAddMonoidHom

theorem restrict_toDerived (i : U ≤ V) (q : ℕ)
    (x : ambient (underlying (X := X) M) V q) :
    restrictDerived (X := X) M i q (toDerived (X := X) M V q x) =
      toDerived (X := X) M U q (Along.restriction i x) := by
  exact congrArg (fun y => toDerived (X := X) M U q
    (restrictCoh (underlying (X := X) M) i q y)) ((toDerived (X := X) M V q).symm_apply_apply x)

theorem restrictDerived_comp (i : U ≤ V) (j : V ≤ W)
    (x : atOpen (X := X) M W n) :
    restrictDerived (X := X) M (i.trans j) n x =
      restrictDerived (X := X) M i n (restrictDerived (X := X) M j n x) := by
  obtain ⟨x,rfl⟩ := (toDerived (X := X) M W n).surjective x
  rw [restrict_toDerived,restrict_toDerived,restrict_toDerived]
  exact congrArg _ (restrictCoh_comp (F := underlying (X := X) M) i j x)

variable (m : Oka.AnalyticSheaf.Coherent X.R M)
include m

theorem Bumped.surjective_derived (w : Bumped X.A U V) {q : ℕ} (hq : 0 < q) :
    Function.Surjective (restrictDerived (X := X) M w.le q) :=
  (toDerived (X := X) M U q).surjective.comp
    ((w.surjective m hq).comp (toDerived (X := X) M V q).symm.surjective)

theorem Bumped.bijective_derived (w : Bumped X.A U V) {q : ℕ} (hq : 1 < q) :
    Function.Bijective (restrictDerived (X := X) M w.le q) :=
  (toDerived (X := X) M U q).bijective.comp
    ((w.bijective m hq).comp (toDerived (X := X) M V q).symm.bijective)

end ANNS.ChapterIII.Bumping

