module

public import ANNS.ChapterIII.LocalBlowClosure

/-! # ANNS III.2.71–72. Making the strict transform smooth with no ambient smoothness condition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1340000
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

/-- Make a closed subspace smooth by lifting its resolution over W.
The ambient space is only assumed complex and reduced. -/
theorem strict_of_steps (e : T ≅ M.ideal.object) (s : Steps ρ A n)
    (h : IsComplexSpace R) (r : Reduced R) (w : AnalyticSubset R W) (d : Dense Wᶜ)
    (u : A ⊆ (includeMap e).val.base ⁻¹' W)
    (b : Dense ((includeMap e).val.base ⁻¹' W)ᶜ) (g : IsComplexManifold S) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W n ∧
      Smooth G (strict π W M.ideal.support) := by
  obtain ⟨G,π,D,f,t,j⟩ := lift_steps s e h r w d u
  have l := smooth_range f g
  have m := (s.enlarge u).over (analytic_preimage w (includeMap e)) b
  have z := strict_range (t.over w d) m (analytic_closed l.1) j
  rw [image_ideal e] at z
  exact ⟨G,π,t,by rwa [z]⟩

theorem strict_of_smoothing (h : IsComplexSpace R) (r : Reduced R)
    (w : AnalyticSubset R W) (d : Dense Wᶜ) (z : AnalyticSubset R Z)
    (u : singular (vanishing R Z).object ⊆ (vanishing R Z).inclusionMap.val.base ⁻¹' W)
    (b : Dense ((vanishing R Z).inclusionMap.val.base ⁻¹' W)ᶜ)
    {f : S ⟶ (vanishing R Z).object}
    (s : Steps f (singular (vanishing R Z).object) n) (g : IsComplexManifold S) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W n ∧ Smooth G (strict π W Z) := by
  let M : FiniteIdeal R := ⟨vanishing R Z,finite_vanishing h z⟩
  have a := strict_of_steps (M := M) (Iso.refl _) s h r w d
    (by simpa only [includeMap,Iso.refl_hom,Category.id_comp] using u)
    (by simpa only [includeMap,Iso.refl_hom,Category.id_comp] using b) g
  have q : M.ideal.support = Z := support_vanishing z
  rwa [q] at a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
