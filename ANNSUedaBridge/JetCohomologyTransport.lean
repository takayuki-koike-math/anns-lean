module

public import ANNSUedaBridge.JetCohomologyLeray

/-! # ANNS IV.2.28. Changing diagrams and composing comparisons -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}


/-- Move the comparison across an isomorphism of inverse systems,
preserving the legs of the comparison cone. -/
theorem post_diagram {D E : ℕᵒᵖ ⥤ AbSheaf X} (u : D ≅ E)
    (F : AbSheaf X ⥤ AddCommGrpCat.{0}) (h : IsIso (limit.post D F)) :
    IsIso (limit.post E F) := by
  let w := Functor.isoWhiskerRight u F
  have g : limit.post D F ≫ (lim.mapIso w).hom =
      F.map (lim.mapIso u).hom ≫ limit.post E F := by
    apply limit.hom_ext
    intro i
    change (limit.post D F ≫ limMap w.hom) ≫ limit.π (E ⋙ F) i =
      (F.map (limMap u.hom) ≫ limit.post E F) ≫ limit.π (E ⋙ F) i
    rw [Category.assoc,Category.assoc,limMap_π,limit.post_π,← Category.assoc,
      limit.post_π,← F.map_comp,limMap_π,F.map_comp]
    rfl
  have t : limit.post E F = inv (F.map (lim.mapIso u).hom) ≫
      limit.post D F ≫ (lim.mapIso w).hom := by
    rw [g,IsIso.inv_hom_id_assoc]
  rw [t]
  infer_instance

theorem post_composite (D : ℕᵒᵖ ⥤ AbSheaf X) (F : AbSheaf X ⥤ AbSheaf Y)
    (G : AbSheaf Y ⥤ AddCommGrpCat.{0}) [PreservesLimit D F]
    (h : IsIso (limit.post (D ⋙ F) G)) : IsIso (limit.post D (F ⋙ G)) := by
  have e : limit.post D (F ⋙ G) = G.map (limit.post D F) ≫ limit.post (D ⋙ F) G := by
    apply limit.hom_ext
    intro i
    change limit.post D (F ⋙ G) ≫ limit.π _ i =
      (G.map (limit.post D F) ≫ limit.post (D ⋙ F) G) ≫ limit.π ((D ⋙ F) ⋙ G) i
    rw [Category.assoc,limit.post_π,limit.post_π,← G.map_comp,limit.post_π]
    rfl
  rw [e]
  infer_instance

end JetCohomology
end ANNS.ChapterIV.SteinLimit
