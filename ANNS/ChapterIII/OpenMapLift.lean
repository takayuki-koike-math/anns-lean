module

public import ANNS.ChapterIII.OpenMapLocal
public import ANNS.ChapterIII.AmbientRealization

/-! # ANNS III.2.71–72. A pointwise criterion for the universal property -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L B C : LocRingSpC} {α : Type}
open Modification IdentityGluing Cartier Cartier.Pullback
open QuotientCoherence (germAt germAt_res)
attribute [local instance] OpenLift.incl_open
variable {U : Opens R.space} {V : Opens T.space} {x : T.space}

variable {I : DefiningIdeal R} {π : T ⟶ R}

def LocalLift (π : T ⟶ R) (f : S ⟶ R) (x : S.space) : Prop :=
  ∃ (L : LocRingSpC) (i : L ⟶ S) (v : L ⟶ T),
    LocallyRingedSpace.IsOpenImmersion i.val ∧ x ∈ range i.val.base ∧ v ≫ π = i ≫ f

theorem lift_global (a : Over π I.support)
    (f : S ⟶ R) (k : IsComplexSpace S)
    (hf : Modules.Invertible (extendIdeal f I).asModule)
    (hl : ∀ x, LocalLift π f x) :
    ∃! u : S ⟶ T, u ≫ π = f := by
  let P := fun {L : LocRingSpC} (i : L ⟶ S) (v : L ⟶ T) => v ≫ π = i ≫ f
  have res : ∀ {L B : LocRingSpC} (i : L ⟶ S) (v : L ⟶ T) (j : B ⟶ L),
      LocallyRingedSpace.IsOpenImmersion i.val → LocallyRingedSpace.IsOpenImmersion j.val →
      P i v → P (j ≫ i) (j ≫ v) := by
    intro L B i v j _ _ e
    unfold P at *
    rw [Category.assoc,e,Category.assoc]
  have uniq : ∀ {L : LocRingSpC} (i : L ⟶ S) (u v : L ⟶ T),
      LocallyRingedSpace.IsOpenImmersion i.val → P i u → P i v → u = v := by
    intro L i u v hi hu hv
    exact StrictBlowup.unique a (i ≫ f) (space_out i k)
      (by rw [extend_comp]; exact invertible_pull i hf) hu hv
  obtain ⟨u,hu⟩ := assemble P res uniq hl
  have e : u ≫ π = f := by
    apply hom_ext
    intro x
    obtain ⟨L,i,hi,hx,ht⟩ := hu x
    exact ⟨L,i,hi,hx,(Category.assoc _ _ _).symm.trans ht⟩
  exact ⟨u,e,fun v hv => StrictBlowup.unique a f k hf hv e⟩

theorem local_off (a : Over π I.support) (f : S ⟶ R) (x : S.space)
    (hx : f.val.base x ∉ I.support) : LocalLift π f x := by
  let D := Modification.above f a.analytic
  let i := inclusion S D
  obtain ⟨u,hu,_⟩ := lift_off a (i ≫ f) (by rintro _ ⟨z,rfl⟩; exact z.property)
  exact ⟨_,i,u,OpenLift.incl_open _ _,⟨⟨x,hx⟩,rfl⟩,hu⟩

theorem universal_at_center (a : Over π I.support)
    (hi : Modules.Invertible (extendIdeal π I).asModule)
    (loc : ∀ {S : LocRingSpC} (f : S ⟶ R), IsComplexSpace S →
      Modules.Invertible (extendIdeal f I).asModule →
      ∀ x, f.val.base x ∈ I.support → LocalLift π f x) :
    BlowsUp I π := by
  refine ⟨a.source,a.target,hi,?_⟩
  intro S f k hf
  apply lift_global a f k hf
  intro x
  by_cases hx : f.val.base x ∈ I.support
  · exact loc f k hf x hx
  exact local_off a f x hx

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent
