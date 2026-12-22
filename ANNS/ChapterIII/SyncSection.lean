module

public import ANNS.ChapterIII.SyncBindingEnd

/-! # ANNS III.2.71–72. The coefficient problem on a moving hypersurface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {M A C : FiniteIdeal R} {B D H₁ : FiniteIdeal S}
    {M₁ A₁ C₁ : FiniteIdeal T} {B₁ D₁ H₂ : FiniteIdeal L}
    {i : G ⟶ R} {j : G ⟶ S} {l₁ : J ⟶ M.ideal.object} {l₂ : J ⟶ H₁.ideal.object}
    {f : M.ideal.object ⟶ P} {g : H₁.ideal.object ⟶ Q}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
variable {x : SliceData R P} {y : SliceData S Q}
    {x₁ : SliceData T U} {y₁ : SliceData L V}
attribute [local instance] SliceData.immersion
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space}
    {Γ : Comparisons R} {Δ : Comparisons S} {P₁ P₂ : Method}
open Nat (factorial factorial_pos)
variable {p : Problem R} {q : Problem P} {J₀ : FiniteIdeal P} {Λ : Comparisons P} {Y₀ : Set P.space}

namespace SliceData

/-- Current ambient and restricted coefficient data. The condition on the
boundary is an inclusion, since the lower space may carry extra labels. -/
structure SectionOf (n : ℕ) (x : SliceData R P) (p : Problem R) (q : Problem P) : Prop where
  coefficients : ∃ C : FiniteIdeal R, CoefficientTransform p.ideal n x.equation C ∧
    C.pull x.equation.ideal.inclusionMap = q.ideal.pull x.map
  axes : ∃ (ι : Type) (_ : Fintype ι) (F : ι → Set R.space),
    Boundary (augmented x.equation.ideal.support F) ∧
    p.boundary = x.equation.ideal.support ∪ selected F Finset.univ ∧
    x.equation.ideal.inclusionMap.val.base ⁻¹' selected F Finset.univ ⊆
      x.map.val.base ⁻¹' q.boundary
  target : x.equation.ideal.inclusionMap.val.base ⁻¹' p.target ⊆ x.map.val.base ⁻¹' q.target
  generated : p.family.Generated
  keeps : p.family.Keeps x.equation
  linked : Marked.Linked p.family x.equation q.family x.map

def sectionOf (n : ℕ) : Binding rule where
  holds := SectionOf n

theorem SectionOf.finish (v : SectionOf n x p q)
    (e : locus q.ideal.ideal (factorial (n+1)) = ∅) : locus p.ideal.ideal (n+1) = ∅ := by
  obtain ⟨C,c,f⟩ := v.coefficients
  rw [← c.image,f,FiniteIdeal.locus_pull,e,preimage_empty,image_empty]

end SliceData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
