module

public import ANNS.ChapterIII.LocalBlowStrict
public import ANNS.ChapterIII.SamuelSaturateResolution

/-! # ANNS III.2.71–72. Smoothing a closed subspace over a compact analytic exceptional locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1385000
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
open Marked (FiniteIdeal)
variable {I : DefiningIdeal R} {M : FiniteIdeal R} {e : T ≅ M.ideal.object}

/-- Smooth points of an analytic subset away from a specified locus. -/
def SmoothOutside (R : LocRingSpC) (Z W : Set R.space) : Prop :=
  ∀ x ∈ Z, x ∉ W → ∃ k, SmoothLocus.At R Z x k

theorem singular_inside (z : AnalyticSubset R Z) (s : SmoothOutside R Z W) :
    singular (vanishing R Z).object ⊆ (vanishing R Z).inclusionMap.val.base ⁻¹' W := by
  intro x hx
  by_contra u
  have e := (vanishing R Z).inclusion_range.trans (support_vanishing z)
  obtain ⟨k,b⟩ := s _ (e.le ⟨x,rfl⟩) u
  exact hx ⟨k,(SmoothLocus.at_iff (A := Z) x).mp b⟩

theorem dense_inside (z : AnalyticSubset R Z) (d : Z ⊆ closure (Z \ W)) :
    Dense ((vanishing R Z).inclusionMap.val.base ⁻¹' W)ᶜ := by
  let f := (vanishing R Z).inclusionMap
  have e : range f.val.base = Z :=
    (vanishing R Z).inclusion_range.trans (support_vanishing z)
  intro x
  rw [(vanishing R Z).presentation.closed.isEmbedding.closure_eq_preimage_closure_image]
  refine closure_mono ?_ (d (e.le ⟨x,rfl⟩))
  rintro y ⟨hy,w⟩
  obtain ⟨p,rfl⟩ := e.ge hy
  exact ⟨p,w,rfl⟩

/-- Resolve the strict transform near an arbitrary compact analytic
exceptional locus, leaving all other points of the ambient space alone. -/
theorem strict_compact (h : IsComplexSpace R) (r : Reduced R)
    (w : AnalyticSubset R W) (d : Dense Wᶜ) (k : IsCompact W)
    (z : AnalyticSubset R Z) (s : SmoothOutside R Z W) (b : Z ⊆ closure (Z \ W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (n : ℕ),
      Steps π W n ∧ Smooth G (strict π W Z) := by
  have u := singular_inside z s
  have c := ((vanishing R Z).presentation.closed.isProperMap.isCompact_preimage k).of_isClosed_subset
    (singular_closed _) u
  obtain ⟨_,g,v,_⟩ := canonical h z
  obtain ⟨S,f,a,_,_,_,⟨n,t⟩,_⟩ := Marked.Samuel.compact_singular_resolution g v c
  obtain ⟨G,π,p⟩ := strict_of_smoothing h r w d z u (dense_inside z b) t a
  exact ⟨G,π,n,p⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
