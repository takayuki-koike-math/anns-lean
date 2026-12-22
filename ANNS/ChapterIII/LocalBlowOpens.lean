module

public import ANNS.ChapterIII.LocalBlowNear

/-! # ANNS III.2.71–72. Equivalence with finite factorization on each relatively compact open -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 907000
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

/-- A neighborhood with compact closure. -/
theorem window (h : IsComplexSpace R) (k : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ IsCompact (closure (U : Set R.space)) := by
  let := remark_2_30 h
  let _ := h.hausdorff
  obtain ⟨B,c,b,_⟩ := exists_compact_between k isOpen_univ (subset_univ _)
  exact ⟨⟨interior B,isOpen_interior⟩,b,
    c.of_isClosed_subset isClosed_closure (closure_minimal interior_subset c.isClosed)⟩

/-- Existence of a finite factorization of the inverse image of every
relatively compact open of the base. No length or coherence is stipulated. -/
def OnOpens (π : G ⟶ R) (W : Set R.space) : Prop :=
  ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
    ∃ (S : LocRingSpC) (ρ : S ⟶ R.restrict U) (n : ℕ),
      Nonempty (Square (inclusion R U) ρ π) ∧ Steps ρ ((inclusion R U).val.base ⁻¹' W) n

theorem Factored.on_opens (a : Factored π W) : OnOpens π W := by
  intro U k
  obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image (inclusion R U) π
  obtain ⟨n,s⟩ := a.on_square D (by rwa [OpenLift.incl_range])
  exact ⟨S,ρ,n,⟨D⟩,s⟩

theorem OnOpens.near (a : OnOpens π W) (h : IsComplexSpace R)
    (k : IsCompact K) : FiniteNear π W K := by
  obtain ⟨U,c,b⟩ := window h k
  obtain ⟨S,ρ,n,D,s⟩ := a U b
  exact ⟨_,inclusion R U,S,ρ,n,inferInstance,c.trans (OpenLift.incl_range R U).ge,D,s⟩

theorem factored_iff (a : Over π W) (h : SmoothOff R W) :
    Factored π W ↔ OnOpens π W :=
  ⟨Factored.on_opens,fun b => of_near a h fun _ => b.near a.target⟩

theorem near_iff (a : Over π W) (h : SmoothOff R W) :
    Factored π W ↔ ∀ K : Set R.space, IsCompact K → FiniteNear π W K :=
  ⟨fun b _ => b.on_opens.near a.target,of_near a h⟩

theorem smoothing_iff :
    Smoothing π ↔ IsComplexManifold G ∧ Over π (singular R) ∧ OnOpens π (singular R) := by
  constructor
  · exact fun a => ⟨a.smooth,a.modification,a.factored.on_opens⟩
  rintro ⟨g,a,b⟩
  exact ⟨⟨a,(factored_iff a (singular_smooth_off R)).mpr b⟩,g⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
