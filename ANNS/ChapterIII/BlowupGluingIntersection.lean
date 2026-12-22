module

public import ANNS.ChapterIII.BlowupGluingTransition

/-! # ANNS III.2.71–72. Recognizing intersections of opens as the pullbacks used in gluing -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open Product (Admits)
open ANNS.ChapterIII.Coherence
attribute [local instance] OpenLift.incl_open
variable {R T S L : LocRingSpC} {I : DefiningIdeal R}

/-- Recognize the triple intersection without any assumptions on the test
objects of the locally ringed space category. -/
theorem intersection {C X Y Z : LocallyRingedSpace.{0}} (i : X ⟶ Z) (j : Y ⟶ Z)
    (l : C ⟶ X) (r : C ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion i] [LocallyRingedSpace.IsOpenImmersion j]
    (e : l ≫ i = r ≫ j) (b : LocallyRingedSpace.IsOpenImmersion (l ≫ i))
    (h : range i.base ∩ range j.base ⊆ range (l ≫ i).base) :
    ∃ t : C ≅ pullback i j, t.hom ≫ pullback.fst _ _ = l ∧ t.hom ≫ pullback.snd _ _ = r := by
  let _ := LocallyRingedSpace.IsOpenImmersion.mono i
  let _ := LocallyRingedSpace.IsOpenImmersion.mono j
  let _ := LocallyRingedSpace.IsOpenImmersion.mono (l ≫ i)
  let a := pullback.lift l r e
  let m := pullback.fst i j ≫ i
  have hm : m = pullback.snd i j ≫ j := pullback.condition
  have he : range m.base ⊆ range (l ≫ i).base := by
    apply Subset.trans _ h
    apply subset_inter
    · rintro _ ⟨p,rfl⟩
      exact ⟨(pullback.fst i j).base p,rfl⟩
    rw [hm]
    rintro _ ⟨p,rfl⟩
    exact ⟨(pullback.snd i j).base p,rfl⟩
  let d := LocallyRingedSpace.IsOpenImmersion.lift (l ≫ i) m he
  have hd : d ≫ l ≫ i = m := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ he
  have hl : a ≫ pullback.fst _ _ = l := pullback.lift_fst _ _ _
  have hr : a ≫ pullback.snd _ _ = r := pullback.lift_snd _ _ _
  have ha : a ≫ m = l ≫ i := by unfold m; rw [← Category.assoc,hl]
  have h₁ : a ≫ d = 𝟙 C := by
    apply (cancel_mono (l ≫ i)).mp
    rw [Category.assoc,hd,ha,Category.id_comp]
  have h₂ : d ≫ a = 𝟙 _ := by
    apply pullback.hom_ext
    · apply (cancel_mono i).mp
      rw [Category.assoc d a (pullback.fst i j),hl,Category.assoc,hd,Category.id_comp]
    · apply (cancel_mono j).mp
      rw [Category.assoc d a (pullback.snd i j),hr,Category.assoc,← e,hd,hm,Category.id_comp]
  exact ⟨⟨a,d,h₁,h₂⟩,hl,hr⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing
