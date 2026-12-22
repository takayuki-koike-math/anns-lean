module

public import ANNS.ChapterIII.SeparateGermResolution
public import ANNS.ChapterIII.SmoothResolution

/-! # ANNS III.2.71–72. Prepending a blow-up and the starting isomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Prefix

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
open Reduction
variable {I : DefiningIdeal R}
open OpenRestriction.Levels Separated
variable {φ : T ⟶ R} {ψ : S ⟶ T}
variable (t : Tower ψ (φ.val.base ⁻¹' W))

/-- Stage 0 starts at R. Stage 1 is the given modification. Stage 2
accounts for the initial isomorphism of the old tower. -/
def obj : ℕ → LocRingSpC
  | 0 => R
  | 1 => T
  | n+2 => t.level n

def initial : ∀ n, obj t n ⟶ R
  | 0 => 𝟙 R
  | 1 => φ
  | n+2 => t.initial n ≫ φ

def edge : ∀ n, obj t (n+1) ⟶ obj t n
  | 0 => φ
  | 1 => t.initial 0
  | n+2 => t.edge n

def tail : ∀ n, S ⟶ obj t n
  | 0 => ψ ≫ φ
  | 1 => ψ
  | n+2 => t.tail n

theorem next : ∀ n, initial t (n+1) = edge t n ≫ initial t n
  | 0 => (Category.comp_id _).symm
  | 1 => rfl
  | n+2 => by
    change t.initial (n+1) ≫ φ = t.edge n ≫ t.initial n ≫ φ
    rw [t.next,Category.assoc]

theorem compatible : ∀ n, tail t n = tail t (n+1) ≫ edge t n
  | 0 => rfl
  | 1 => t.factor 0
  | n+2 => t.compatible n

theorem factor : ∀ n, ψ ≫ φ = tail t n ≫ initial t n
  | 0 => (Category.comp_id _).symm
  | 1 => rfl
  | n+2 => by
    change ψ ≫ φ = t.tail n ≫ t.initial n ≫ φ
    rw [← Category.assoc,← t.factor]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Prefix
