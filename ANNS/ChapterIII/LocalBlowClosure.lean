module

public import ANNS.ChapterIII.LocalBlowLift
public import ANNS.ChapterIII.MarkedValuesOver

/-! # ANNS III.2.71–72. Identifying the endpoint of the lifted sequence with the strict transform -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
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

theorem smooth_all (h : IsComplexManifold R) : Smooth R univ := by
  refine ⟨all_analytic _,?_⟩
  intro x _
  exact (Components.regular_iff (example_2_31_i h)).mp ((Components.manifold_regular h).ge trivial)

theorem smooth_range (e : T ≅ M.ideal.object) (h : IsComplexManifold T) :
    Smooth R (range (includeMap e).val.base) := by
  have u := smooth_center e (smooth_all h)
  rwa [image_univ] at u

/-- The closed embedded upper space is exactly the closure defining the
strict transform, even after a whole sequence of ambient blowups. -/
theorem strict_range {f : S ⟶ G}
    (a : Over π W) (b : Over ρ (i.val.base ⁻¹' W))
    (c : IsClosed (range f.val.base)) (e : f ≫ π = ρ ≫ i) :
    strict π W (range i.val.base) = range f.val.base := by
  have d : π.val.base ⁻¹' (range i.val.base \ W) =
      f.val.base '' (ρ.val.base ⁻¹' (i.val.base ⁻¹' W)ᶜ) := by
    ext x
    constructor
    · rintro ⟨⟨y,hy⟩,hx⟩
      obtain ⟨z,rfl⟩ := b.onto y
      refine ⟨z,?_,Marked.away_injective a hx ((map_comp _ _ e z).trans hy)⟩
      exact fun v => hx (hy ▸ v)
    rintro ⟨z,hz,rfl⟩
    change π.val.base (f.val.base z) ∈ range i.val.base \ W
    rw [map_comp _ _ e]
    exact ⟨⟨_,rfl⟩,hz⟩
  rw [strict,d]
  refine Subset.antisymm (closure_minimal (image_subset_range _ _) c) ?_
  rintro _ ⟨p,rfl⟩
  exact image_closure_subset_closure_image f.val.base.hom.continuous ⟨p,b.dense p,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
