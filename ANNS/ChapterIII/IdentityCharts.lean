module

public import ANNS.ChapterIII.IdentityProper
public import ANNS.ChapterIII.RepresentativesChart

/-! # ANNS III.2.71–72. Quotient charts on both sides of an open immersion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification ComplexTangent
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}

theorem quotient_in (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    {d : ℕ} {Ω : Opens (H d)} {J : DefiningIdeal (model Ω)} (hJ : J.IsCoherent)
    (a : J.object ⟶ T) [LocallyRingedSpace.IsOpenImmersion a.val]
    {x : T.space} (hx : x ∈ range a.val.base) :
    QuotientModeledAt R (i.val.base x) := by
  let f := a ≫ i
  have h : LocallyRingedSpace.IsOpenImmersion f.val := comp_open a i
  let U : Opens R.space := ⟨_,(embedding f).isOpen_range⟩
  obtain ⟨p,rfl⟩ := hx
  refine ⟨U,⟨p,rfl⟩,d,Ω,J,hJ,⟨sameRange (inclusion R U) f ?_⟩⟩
  exact OpenLift.incl_range R U

theorem quotient_out (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (x : T.space) : QuotientModeledAt T x := by
  let U : Opens R.space := ⟨_,(embedding i).isOpen_range⟩
  obtain ⟨d,Ω,n,g,f,hf,⟨p,hp⟩,hu,_⟩ := IteratedQuotient.presentation
    (m := 0) (U := U) h Fin.elim0 (i.val.base x) ⟨x,rfl⟩
  obtain ⟨j,hj,e⟩ := sub_open f i (by rintro _ ⟨q,rfl⟩; exact hu q)
  have hx : j.val.base p = x := (embedding i).injective ((map_comp j i e p).trans hp)
  let V : Opens T.space := ⟨_,(embedding j).isOpen_range⟩
  refine ⟨V,⟨p,hx⟩,d,Ω,IteratedQuotient.equations (R := model Ω) g,
    DefiningIdeal.generated_coherent _ (Atlas.domain Ω).coherent,
    ⟨sameRange (inclusion T V) j ?_⟩⟩
  exact OpenLift.incl_range T V

theorem space_in (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace T) (x : T.space) :
    QuotientModeledAt R (i.val.base x) := by
  let P := h.patch x
  exact quotient_in i P.coherent P.i ⟨P.center,P.atCenter⟩

theorem space_out (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) : IsComplexSpace T := by
  let := h.hausdorff
  let := h.countable
  have e : Topology.IsEmbedding (i.val.base : T.space → R.space) :=
    (embedding i).toIsEmbedding
  exact ⟨Topology.IsEmbedding.t2Space (X := T.space) (Y := R.space) e,
    Topology.IsEmbedding.secondCountableTopology (α := T.space) (β := R.space) e,
    quotient_out i h⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
