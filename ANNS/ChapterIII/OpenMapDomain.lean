module

public import ANNS.ChapterIII.OpenMapTuple

/-! # ANNS III.2.71–72. Coordinate domains represent tuples of sections on all complex spaces -/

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

open LocalCoordinates LocalComparison Atlas ANNS.ChapterIII.ComplexTangent
variable {n m : ℕ} {Ω : Opens (H n)} {Δ : Opens (H m)}

theorem exists_tuple (h : IsComplexSpace R) (s : Fin m → Sections R.space ⊤)
    (hs : ∀ z, tuple (R := R) s z ∈ Δ) :
    ∃! f : R ⟶ model Δ, ∀ k, pull f (coord Δ k) = s k := by
  let P := fun {L : LocRingSpC} (i : L ⟶ R) (f : L ⟶ model Δ) =>
    ∀ k, pull f (coord Δ k) = pull i (s k)
  have res : ∀ {L B : LocRingSpC} (i : L ⟶ R) (v : L ⟶ model Δ) (j : B ⟶ L),
      LocallyRingedSpace.IsOpenImmersion i.val → LocallyRingedSpace.IsOpenImmersion j.val →
      P i v → P (j ≫ i) (j ≫ v) := by
    intro L B i v j _ _ e k
    rw [pull_comp,pull_comp,e k]
  have uniq : ∀ {L : LocRingSpC} (i : L ⟶ R) (u v : L ⟶ model Δ),
      LocallyRingedSpace.IsOpenImmersion i.val → P i u → P i v → u = v := by
    intro L i u v hi hu hv
    exact morphism_ext u v (space_out i h).noetherian fun j => (hu j).trans (hv j).symm
  obtain ⟨f,hf⟩ := assemble P res uniq (fun p => local_tuple h s p (hs p))
  have he (k : Fin m) : pull f (coord Δ k) = s k := by
    apply TopCat.Presheaf.section_ext R.space.sheaf
    intro x _
    obtain ⟨L,i,hi,⟨p,rfl⟩,hp⟩ := hf x
    exact open_germ i p (s := pull f (coord Δ k)) (t := s k)
      ((pull_comp i f (coord Δ k)).symm.trans (hp k))
  exact ⟨f,he,fun v hv => morphism_ext v f h.noetherian fun k => (hv k).trans (he k).symm⟩

theorem map_iff (h : IsComplexSpace R) (s : Fin m → Sections R.space ⊤) :
    (∃! f : R ⟶ model Δ, ∀ k, pull f (coord Δ k) = s k) ↔
      ∀ z, tuple (R := R) s z ∈ Δ := by
  refine ⟨?_,exists_tuple h s⟩
  rintro ⟨f,hf,_⟩ p
  have e : tuple (R := R) s p = (show Δ from f.val.base p).val := by
    funext i
    rw [tuple,← hf,← base_coord]
  rw [e]
  exact (show Δ from f.val.base p).property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent
