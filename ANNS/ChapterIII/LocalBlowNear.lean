module

public import ANNS.ChapterIII.LocalBlowInside

/-! # ANNS III.2.71–72. Uniformity on compact parts follows from a single finite factorization nearby -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1370000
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

theorem smooth_restrict (h : SmoothOff R W) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] : SmoothOff T (i.val.base ⁻¹' W) := by
  intro x hx
  obtain ⟨n,g⟩ := h (i.val.base x) hx
  exact ⟨n,(ModeledAt.open_iff i).mp g⟩

/-- A factorization in one neighborhood of K gives a bound for all
restrictions whose exceptional set maps into K. -/
theorem bound_from (a : Over π W) (h : SmoothOff R W)
    [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)
    (c : K ⊆ range i.val.base) (s : Steps ρ (i.val.base ⁻¹' W) n) :
    Bound π W K n := by
  intro L Q b hb φ E e
  let V : Opens L.space := ⟨b.val.base ⁻¹' range i.val.base,
    (embedding i).isOpen_range.preimage b.val.base.hom.continuous⟩
  let j := inclusion L V
  have l : b.val.base ⁻¹' W ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    exact fun y hy => c (e ⟨⟨y,rfl⟩,hy⟩)
  obtain ⟨P,f,⟨F⟩⟩ := inverse_image j φ
  let _ := comp_open j b
  have m : range (j ≫ b).val.base ⊆ range i.val.base := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  obtain ⟨v,hv,t⟩ := sub_open (j ≫ b) i m
  obtain ⟨H⟩ := inside D (nested E F) t
  obtain ⟨r,d,z⟩ := steps_on_square H (modification D a) s
  change Steps f ((v ≫ i).val.base ⁻¹' W) r at z
  rw [t] at z
  exact ⟨r,d,across F (modification E a) (smooth_restrict h b) l z⟩

def FiniteNear (π : G ⟶ R) (W K : Set R.space) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R) (S : LocRingSpC) (ρ : S ⟶ T) (n : ℕ),
    LocallyRingedSpace.IsOpenImmersion i.val ∧ K ⊆ range i.val.base ∧
      Nonempty (Square i ρ π) ∧ Steps ρ (i.val.base ⁻¹' W) n

theorem of_near (a : Over π W) (h : SmoothOff R W)
    (b : ∀ K : Set R.space, IsCompact K → FiniteNear π W K) : Factored π W := by
  intro K k
  obtain ⟨T,i,S,ρ,n,hi,c,⟨D⟩,s⟩ := b K k
  exact ⟨n,bound_from a h D c s⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
