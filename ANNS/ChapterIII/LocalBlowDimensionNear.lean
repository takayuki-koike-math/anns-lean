module

public import ANNS.ChapterIII.LocalBlowDimensionParts

/-! # ANNS III.2.71–72. All components through a normal crossing point have the same dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1320000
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

namespace ByDimension

/-- An open normal crossing presentation implies constancy of the
local dimension on a neighborhood in the original space. -/
theorem near_dim (h : IsComplexSpace R) (r : Reduced R) (a : LocalPresentation R x) :
    ∀ᶠ y in 𝓝 x, localDim R y = localDim R x := by
  obtain ⟨b,p,rfl⟩ := piece_of_presentation h r a
  have e : Filter.map b.enter.val.base (𝓝 p) = 𝓝 (b.enter.val.base p) :=
    b.immersion.base_open.map_nhds_eq p
  rw [← e,Filter.eventually_map]
  filter_upwards [IsLocallyConstant.eventually_eq (constant_union b.good b.parts) p] with q hq
  rw [Dimension.open_eq,Dimension.open_eq,hq]

/-- Every global component through a point with a crossing
presentation has the same dimension there. -/
theorem part_dim (h : IsComplexSpace R) (r : Reduced R) (a : LocalPresentation R x)
    (b : x ∈ part h n) : localDim R x = n := by
  obtain ⟨i,t⟩ := mem_iUnion.mp b
  have c : x ∈ closure i.val.val := t
  obtain ⟨y,v,l⟩ := ((mem_closure_iff_frequently.mp c).and_eventually (near_dim h r a)).exists
  exact l.symm.trans (((piece_value h i.val).choose_spec y v).trans
    (congrArg (fun d : ℕ => (d : Dimension.Value)) i.property))

theorem mem_part (h : IsComplexSpace R) (r : Reduced R) (a : LocalPresentation R x) :
    x ∈ part h n ↔ localDim R x = n := by
  refine ⟨part_dim h r a,fun e => ?_⟩
  obtain ⟨m,u⟩ := cover h x
  have v := (part_dim h r a u).symm.trans e
  have l : m = n := by exact_mod_cast v
  exact l ▸ u

theorem inside (h : IsComplexSpace R) (r : Reduced R) (a : LocalPresentation R x)
    (b : x ∈ part h n) : x ∈ interior (part h n) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(goodPart R).isOpen.mem_nhds a,near_dim h r a] with y g l
  exact (mem_part h r g).mpr (l.trans (part_dim h r a b))

theorem unique (h : IsComplexSpace R) (r : Reduced R) (a : LocalPresentation R x)
    (b : x ∈ part h m) (c : x ∈ part h n) : m = n := by
  exact_mod_cast (part_dim h r a b).symm.trans (part_dim h r a c)

end ByDimension

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
