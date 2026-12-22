module

public import ANNS.ChapterIII.KazamaInverseDerived

/-! # ANNS III.2.198. Coefficients of a morphism of locally ringed complex spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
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
variable {R S : LocRingSpC} (p : R ⟶ S)

abbrev additive (R : LocRingSpC) :=
  (SheafOfModules.toSheaf (structureSheaf R)).obj (SheafOfModules.unit (structureSheaf R))

def coefficient : additive S ⟶ (BaseMap.push p.val.base).obj (additive R) where
  hom := { app := fun V => AddCommGrpCat.ofHom (p.val.c.app V).hom.toAddMonoidHom
           naturality := by
             intro V W k
             ext s
             exact ConcreteCategory.congr_hom (p.val.c.naturality k) s }

end ANNS.ChapterIII.Kazama.InverseImage
