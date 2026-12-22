module

public import ANNS.ChapterIII.KazamaInverseExt
public import ANNS.ChapterIII.BumpLinearDelta

/-! # ANNS III.2.198. Transporting inverse image to the two restricted right derived groups -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1130000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.InverseImage

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.Comparison.Along
open Oka.Grauert Oka.Stein Set Function
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open Oka.Grauert.AnalyticSpace Oka.Grauert.Serre
open ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.Coherence
open scoped ANNS.ChapterIII.SectionTopology
open Oka.Transfer CategoryTheory.Abelian
attribute [local instance] has_ext
open ANNS.ChapterII.Underlying
variable {X Y : AnalyticSpace} {G H : Opens X} {B D : Opens Y}
variable (M : SheafOfModules.{0} X.R) (N : SheafOfModules.{0} Y.R)
variable (f : TopCat.of Y ⟶ TopCat.of X)
variable (i : B ≤ BaseMap.pre f G) (j : D ≤ BaseMap.pre f H)
variable (a : underlying (X:=X) M ⟶ (BaseMap.push f).obj (underlying (X:=Y) N))

def derived (n : ℕ) :
    atOpen (X:=X) M G n →+ atOpen (X:=Y) N B n :=
  (toDerived (X:=Y) N B n).toAddMonoidHom.comp
    ((pullExt f i a n).comp (toDerived (X:=X) M G n).symm.toAddMonoidHom)

theorem derived_ext (n : ℕ) (x : ambient (underlying (X:=X) M) G n) :
    derived (X:=X) (Y:=Y) M N f i a n (toDerived (X:=X) M G n x) =
      toDerived (X:=Y) N B n (pullExt f i a n x) :=
  congrArg (fun y => toDerived (X:=Y) N B n (pullExt f i a n y))
    ((toDerived (X:=X) M G n).symm_apply_apply x)

theorem derived_obstruction (s : Oka.Transfer.Sec M (G ⊓ H)) :
    let _ := atOpenScalars (X:=X) M (G ⊔ H) 1
    let _ := atOpenScalars (X:=Y) N (B ⊔ D) 1
    derived (X:=X) (Y:=Y) M N f (sup_pre f i j) a 1 (obstructionLinear (X:=X) M G H s) =
      obstructionLinear (X:=Y) N B D (onSec f (inf_pre f i j) a s) := by
  let _ := atOpenScalars (X:=X) M (G ⊔ H) 1
  let _ := atOpenScalars (X:=Y) N (B ⊔ D) 1
  exact (derived_ext (X:=X) (Y:=Y) M N f (sup_pre f i j) a 1
    (obstruction (underlying (X:=X) M) G H s)).trans
      (congrArg (toDerived (X:=Y) N (B ⊔ D) 1) (pullExt_obstruction f i j a s))

end ANNS.ChapterIII.Kazama.InverseImage
