module

public import ANNS.ChapterIII.LocalBlowIncluded
public import ANNS.ChapterIII.LimitGluingProper

/-! # ANNS III.2.71–72. A common test for gluing compatible modifications by their final morphisms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1198000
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
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}

/-- Comparison of final morphisms only. No comparison of intermediate
stages or order of blowups is required. -/
def Compatible (P : ι → Chart W) : Prop :=
  ∀ i j, ∃ k, (P i).Included (P k) ∧ (P j).Included (P k)

namespace Compatible

def test (P : ι → Chart W) : LimitGluing.Test R where
  accepts {T} f := ∀ {S : LocRingSpC} (i : S ⟶ T)
    [LocallyRingedSpace.IsOpenImmersion i.val] (j : ι),
      (∀ x, (i ≫ f).val.base x ∈ (P j).region) →
      ∃! u : S ⟶ (P j).top, u ≫ (P j).map = i ≫ f
  restrict := by
    intro S T i hi f a L v hv j h
    let _ := comp_open v i
    rw [← Category.assoc] at h ⊢
    exact a (v ≫ i) j h

variable (a : Compatible P₀)

def piece (k : ι) : LimitGluing.Piece (test P₀) where
  region := (P₀ k).region
  obj := (P₀ k).top
  proj := (P₀ k).map
  complex := (P₀ k).proper.source
  inside := (P₀ k).inside
  inv := by
    intro T i hi j h
    obtain ⟨l,u,v⟩ := a k j
    exact u.lift v i h
  universal := by
    intro T f _ b h
    let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 T : T ⟶ T).val := iso_open (Iso.refl T)
    have w : ∀ x, (𝟙 T ≫ f).val.base x ∈ (P₀ k).region := by rwa [Category.id_comp]
    have l := b (𝟙 T) k w
    rwa [Category.id_comp] at l

end Compatible

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
