module

public import ANNS.ChapterIII.LocalBlowLabelChain

/-! # ANNS III.2.71–72. Grouping the global irreducible components into locally finite analytic sets by dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1210000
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
open Monomial Monomial.LocalCrossing
open Depth
variable {C : Set R.space} {x : R.space} {y : T.space}

open Branches IdentityGluing.Neighbourhoods
variable {Y H : Set R.space}
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension Dimension Components
open scoped ENat
attribute [local instance] Piece.immersion Piece.fin

/-- Reindex an analytic family by grouping all members carrying the
same value. No finiteness hypothesis on the fibers of f is needed. -/
def grouped {ι : Type} (D : ι → Set R.space) (f : ι → ℕ) (n : ℕ) : Set R.space :=
  ⋃ i : {i // f i = n}, D i.val

theorem grouped_analytic {D : ι → Set R.space} (h : IsComplexSpace R)
    (a : LocallyFinite D) (b : ∀ i, AnalyticSubset R (D i)) (f : ι → ℕ) (n : ℕ) :
    AnalyticSubset R (grouped D f n) :=
  Weil.locally_finite_union h _
    (a.comp_injective (Subtype.val_injective (p := (fun i => f i = n))))
    (fun i => b i.val)

theorem grouped_finite {D : ι → Set R.space} (a : LocallyFinite D) (f : ι → ℕ) :
    LocallyFinite (grouped D f) := by
  intro x
  obtain ⟨U,hU,t⟩ := a x
  refine ⟨U,hU,(t.image f).subset ?_⟩
  rintro n ⟨y,hy,h⟩
  obtain ⟨i,v⟩ := mem_iUnion.mp hy
  exact ⟨i.val,⟨y,v,h⟩,i.property⟩

namespace ByDimension

theorem piece_value (h : IsComplexSpace R) (i : pieces R) :
    ∃ d : ℕ, ∀ x ∈ i.val, localDim R x = d := by
  obtain ⟨_,c,e⟩ := piece_properties h i
  obtain ⟨y,hy⟩ := c.nonempty
  obtain ⟨d,l⟩ := Dimension.local_finite h y
  have v : i.val ⊆ regularSet R := e.ge.trans inter_subset_right
  exact ⟨d,fun _ hx => (regular_constant v c.isPreconnected hx hy).trans l⟩

def value (h : IsComplexSpace R) (i : pieces R) : ℕ := (piece_value h i).choose

/-- Union of all global components of dimension n. -/
def part (h : IsComplexSpace R) : ℕ → Set R.space := grouped (family R) (value h)

theorem analytic (h : IsComplexSpace R) (n : ℕ) : AnalyticSubset R (part h n) :=
  grouped_analytic h (family_finite h) (fun i => (family_properties h i).2.1) (value h) n

theorem finite (h : IsComplexSpace R) : LocallyFinite (part h) :=
  grouped_finite (family_finite h) (value h)

theorem cover (h : IsComplexSpace R) (x : R.space) : ∃ n, x ∈ part h n := by
  obtain ⟨i,v⟩ := mem_iUnion.mp ((family_cover h).ge (mem_univ x))
  exact ⟨value h i,mem_iUnion.mpr ⟨⟨i,rfl⟩,v⟩⟩

end ByDimension

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
