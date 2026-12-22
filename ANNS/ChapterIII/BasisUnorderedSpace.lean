module

public import ANNS.ChapterIII.BasisAnalyticOrbit

/-! # Unordered configurations constructed from the source alone. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.SteinCover.Basis

open ComplexTangent
variable {X : Type} [TopologicalSpace X] {ρ : X → ℝ} {x : X}
    {K : Set X} {a : ℝ}

open ComplexGeometry Bumping.Support Oka.Stein Oka.Grauert Oka.Transfer
variable {J : Type}
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Bump Coherence
open ANNS.ChapterIII.SectionTopology
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {R : LocRingSpC} {D : J → Opens R.space}

open ANNS.ChapterIII.Bumping
local notation "Y" => R.space.toTopCat

open LocRingSpC Reduction
attribute [local instance] OpenLift.incl_open




variable {I L : Type} {T S : LocRingSpC} {f : R ⟶ T} {g : R ⟶ S}
    {F : I → Opens R.space}


namespace Configuration
variable {V : Opens (I → R.space)} {G : Subgroup (Equiv.Perm I)}

open Dimension
variable [Finite I]

/-- Open configurations of distinct points, with the Hausdorff instance
supplied by the given complex space. -/
abbrev tuples (I : Type) [Finite I] (r : IsComplexSpace R) : Opens (I → R.space) :=
  let _ := r.hausdorff
  distinct I R.space

theorem stable (I : Type) [Finite I] (r : IsComplexSpace R) :
    Stable ⊤ (tuples I r) := fun π _ z hz =>
  (show Injective z from hz).comp π.injective

theorem freely (I : Type) [Finite I] (r : IsComplexSpace R) :
    Free ⊤ (tuples I r) :=
  free_of_distinct (fun x => x.property)

/-- The data include the ordered product, its open subspace, the
projection, local sections through every point, and the orbit space. -/
def unorderedSpace (I : Type) [Finite I] (r : IsComplexSpace R) (hr : Reduced R) :
    Space R (tuples I r) ⊤ :=
  (exists_space r hr (stable I r) (freely I r)).some

theorem Space.same_set {r : IsComplexSpace R} (D : Space R (tuples I r) ⊤)
    (x y : tuples I r) :
    D.point x = D.point y ↔ range x.val = range y.val := by
  let := r.hausdorff
  rw [(D.relabel (stable I r)).orbit]
  constructor
  · rintro ⟨π,_,he⟩
    rw [← he,π.surjective.range_comp]
  intro h
  obtain ⟨π,hπ⟩ := perm_of_range x y h
  exact ⟨π,trivial,hπ⟩

end Configuration
end ANNS.ChapterIII.SteinCover.Basis
