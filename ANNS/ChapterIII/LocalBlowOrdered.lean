module

public import ANNS.ChapterIII.LocalBlowTwo

/-! # ANNS III.2.71–72. Resolving the crossing with two globally ordered towers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1130000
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
variable {H : Parallel.Family ι G}

/-- There is a simultaneous global order for all blowups. First a
locally stationary sequence over W, then the strict transform of Z,
then another locally stationary sequence above W. -/
theorem SingleOff.ordered (u : SingleOff R Z W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W)
    (c : W ⊆ Z) (a : Split R W)
    (z : AnalyticSubset R Z) (d : Dense Zᶜ) (s : SmoothOutside R Z W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (N : LocRingSpC) (ψ : N ⟶ G)
      (Q : LocRingSpC) (f : Q ⟶ N), Nonempty (Tower π W) ∧ Stage ψ (strict π W Z) ∧
      Nonempty (Tower f ((ψ ≫ π).val.base ⁻¹' W)) ∧ IsComplexManifold Q := by
  obtain ⟨G,π,N,ψ,Q,f,m,t,b,_,g⟩ := u.factorization h hr w c a z d s
  have r : IsProperMap (ψ ≫ π).val.base := m.modification.proper.comp t.over.proper
  exact ⟨G,π,N,ψ,Q,f,a.tower m,t,(a.pull h r).tower b,g⟩

theorem two_of_three {f : Q ⟶ N} (p : Tower π W) (t : Stage ψ (strict π W Z))
    (r : Tower f ((ψ ≫ π).val.base ⁻¹' W)) (c : W ⊆ Z) (z : AnalyticSubset R Z) :
    TwoTowers (f ≫ ψ ≫ π) Z := by
  have v : (ψ ≫ π).val.base ⁻¹' W ⊆ ψ.val.base ⁻¹' (π.val.base ⁻¹' Z) :=
    preimage_mono (preimage_mono c)
  refine ⟨G,π,f ≫ ψ,Category.assoc _ _ _,⟨widenTower p c⟩,?_⟩
  exact ⟨Prefix.prepend (widenTower r v)
    (.inr ⟨_,t,strict_subset π W (analytic_closed z)⟩)⟩

theorem SingleOff.two (u : SingleOff R Z W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W)
    (c : W ⊆ Z) (a : Split R W)
    (z : AnalyticSubset R Z) (d : Dense Zᶜ) (s : SmoothOutside R Z W) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ R), TwoTowers f Z ∧ IsComplexManifold Q := by
  obtain ⟨G,π,N,ψ,Q,f,⟨p⟩,t,⟨r⟩,g⟩ := u.ordered h hr w c a z d s
  exact ⟨Q,_,two_of_three p t r c z,g⟩

theorem DoubleOutside.two (a : DoubleOutside R W) (h : IsComplexSpace R) (hr : Reduced R)
    (w : AnalyticSubset R W) (c : W ⊆ singular R) (b : Split R W) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ R), TwoTowers f (singular R) ∧ IsComplexManifold Q :=
  SingleOff.two (a.single h hr) h hr w c b (SingularLocus.analytic h) (dense_outside h hr)
    (a.smooth h hr w)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
