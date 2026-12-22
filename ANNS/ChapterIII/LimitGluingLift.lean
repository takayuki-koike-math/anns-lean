module

public import ANNS.ChapterIII.LimitGluingLocal
public import ANNS.ChapterIII.OpenMapLift

/-! # ANNS III.2.72. Unique lifting of accepted maps over a cover of the base -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {R T S L : LocRingSpC} {I : Test R}

attribute [local instance] Piece.enter_open
variable {ι : Type} (P : ι → Piece I)

attribute [local instance] enter_open

open StrictBlowup.Descent

theorem lift (c : Covers P) (f : T ⟶ R) (k : IsComplexSpace T)
    (hf : I.accepts f) :
    ∃! u : T ⟶ total P, u ≫ projection P = f := by
  let Q := fun {L : LocRingSpC} (i : L ⟶ T) (v : L ⟶ total P) => v ≫ projection P = i ≫ f
  have res : ∀ {L B : LocRingSpC} (i : L ⟶ T) (v : L ⟶ total P) (j : B ⟶ L),
      LocallyRingedSpace.IsOpenImmersion i.val → LocallyRingedSpace.IsOpenImmersion j.val →
      Q i v → Q (j ≫ i) (j ≫ v) := by
    intro L B i v j _ _ e
    unfold Q at *
    rw [Category.assoc,e,Category.assoc]
  have uniq : ∀ {L : LocRingSpC} (i : L ⟶ T) (u v : L ⟶ total P),
      LocallyRingedSpace.IsOpenImmersion i.val → Q i u → Q i v → u = v := by
    intro L i u v hi hu hv
    exact local_unique P c (i ≫ f) (space_out i k)
      (I.restrict i hf) hu hv
  have hl (x : T.space) : LocalLift (projection P) f x := by
    obtain ⟨b,hb⟩ := c (f.val.base x)
    let V := Cartier.Pullback.pre f (P b).region
    let i := inclusion T V
    obtain ⟨v,hv,_⟩ := over_region P (i ≫ f) (space_out i k)
      (I.restrict i hf) b (fun z => z.property)
    exact ⟨_,i,v,OpenLift.incl_open _ _,⟨⟨x,hb⟩,rfl⟩,hv⟩
  obtain ⟨u,hu⟩ := assemble Q res uniq hl
  have e : u ≫ projection P = f := by
    apply StrictBlowup.Descent.hom_ext
    intro x
    obtain ⟨L,i,hi,hx,ht⟩ := hu x
    exact ⟨L,i,hi,hx,(Category.assoc _ _ _).symm.trans ht⟩
  exact ⟨u,e,fun v hv => local_unique P c f k hf hv e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing
