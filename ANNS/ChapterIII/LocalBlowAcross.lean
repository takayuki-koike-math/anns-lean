module

public import ANNS.ChapterIII.LocalBlowExtend

/-! # ANNS III.2.71–72. Extension of finite factorizations on compact parts past other singularities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1162000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

/-- A bound in a neighborhood of K ∩ W is enough. The comparison uses a
full restriction to the intersection, then extension of the same map. -/
theorem Bound.extend [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)
    (a : Over π W) (c : K ∩ W ⊆ range i.val.base)
    (s : Bound ρ (i.val.base ⁻¹' W) (i.val.base ⁻¹' (K ∩ W)) n) :
    Bound π W K n := by
  intro L Q b hb φ E e
  let V : Opens L.space := ⟨b.val.base ⁻¹' range i.val.base,
    (embedding i).isOpen_range.preimage b.val.base.hom.continuous⟩
  let j := inclusion L V
  have l : b.val.base ⁻¹' W ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    exact fun y hy => c ⟨e ⟨⟨y,rfl⟩,hy⟩,hy⟩
  obtain ⟨P,f,⟨F⟩⟩ := inverse_image j φ
  let _ := comp_open j b
  have m : range (j ≫ b).val.base ⊆ range i.val.base := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  obtain ⟨v,hv,t⟩ := sub_open (j ≫ b) i m
  obtain ⟨H⟩ := inside D (nested E F) t
  have p : range v.val.base ∩ i.val.base ⁻¹' W ⊆ i.val.base ⁻¹' (K ∩ W) := by
    rintro _ ⟨⟨x,rfl⟩,y⟩
    exact ⟨e ⟨⟨j.val.base x,(map_comp _ _ t x).symm⟩,y⟩,y⟩
  obtain ⟨r,d,z⟩ := s H p
  change Steps f ((v ≫ i).val.base ⁻¹' W) r at z
  rw [t] at z
  exact ⟨r,d,extend_prescribed F (modification E a) l z⟩

theorem Factored.extend [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)
    (a : Over π W) (c : W ⊆ range i.val.base)
    (b : Factored ρ (i.val.base ⁻¹' W)) : Factored π W := by
  intro K k
  have u : K ∩ W ⊆ range i.val.base := inter_subset_right.trans c
  obtain ⟨n,s⟩ := b _ (compact_preimage_open i u (k.inter_right (analytic_closed a.analytic)))
  exact ⟨n,s.extend D a u⟩

theorem extend_local (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W)
    (c : W ⊆ range i.val.base) (b : ModificationByCenters ρ (i.val.base ⁻¹' W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧ Nonempty (Square i ρ π) := by
  obtain ⟨D⟩ := extension_exists i h hr w c b.modification
  exact ⟨_,_,⟨D.modification,b.factored.extend D.patch D.modification c⟩,⟨D.patch⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
