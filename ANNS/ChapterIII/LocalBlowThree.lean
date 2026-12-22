module

public import ANNS.ChapterIII.LocalBlowSingle

/-! # ANNS III.2.71–72. Resolution by preparing a center, blowing it up, then treating the remaining fibers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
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

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}

/-- The first and third parts may each involve arbitrarily many
blowups as the compact set varies. The middle stage has a single
globally smooth center. -/
theorem SingleOff.factorization (u : SingleOff R Z W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W)
    (c : W ⊆ Z) (a : Split R W)
    (z : AnalyticSubset R Z) (d : Dense Zᶜ) (s : SmoothOutside R Z W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (N : LocRingSpC) (ψ : N ⟶ G)
      (Q : LocRingSpC) (f : Q ⟶ N),
      ModificationByCenters π W ∧ Stage ψ (strict π W Z) ∧
      ModificationByCenters f ((ψ ≫ π).val.base ⁻¹' W) ∧
      ModificationByCenters (f ≫ ψ ≫ π) Z ∧ IsComplexManifold Q := by
  obtain ⟨G,π,m,v⟩ := a.prepare_all h hr w (d.mono (compl_subset_compl.mpr c)) z s
  obtain ⟨N,ψ,t,b,g⟩ := u.step z d c m v
  obtain ⟨Q,f,l,r,k⟩ := a.complete w c b g
  exact ⟨G,π,N,ψ,Q,f,m,t,l,r,k⟩

theorem SingleOff.smoothing (u : SingleOff R (singular R) W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W)
    (c : W ⊆ singular R) (a : Split R W) (s : SmoothOutside R (singular R) W) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ R), Smoothing f := by
  obtain ⟨G,π,N,ψ,Q,f,_,_,_,m,k⟩ :=
    u.factorization h hr w c a (SingularLocus.analytic h) (dense_outside h hr) s
  exact ⟨Q,f ≫ ψ ≫ π,m,k⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
