module

public import ANNS.ChapterIII.BasisInverse

/-! # Relabeling tuples in an unordered configuration. -/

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
open QuotientBasis
variable {Z : Type} [TopologicalSpace Z] {V : Opens (I → Z)}
    {B : J → Opens Z}

variable {W : Type} {m : V → W} {G : Subgroup (Equiv.Perm I)}

/-- The equivalence relation on tuples is induced by a group of relabelings.
We need no compatible choice of orderings on different charts. -/
structure Relabel (G : Subgroup (Equiv.Perm I)) (V : Opens (I → Z)) (m : V → W) : Prop where
  stable : ∀ π ∈ G, ∀ z ∈ V, z ∘ π ∈ V
  orbit : ∀ x y : V, m x = m y ↔ ∃ π ∈ G, x.val ∘ π = y.val

namespace Relabel

variable (Q : Relabel G V m)

def permute (π : Equiv.Perm I) (h : π ∈ G) (x : V) : V :=
  ⟨x.val ∘ π,Q.stable π h _ x.property⟩

theorem continuous (π : Equiv.Perm I) (h : π ∈ G) : Continuous (Q.permute π h) :=
  by
    have hc : Continuous (fun x : V => x.val ∘ π) :=
      continuous_pi fun i => (continuous_apply (π i)).comp continuous_subtypeVal
    exact hc.subtype_mk _

theorem on_fiber (π : Equiv.Perm I) (h : π ∈ G) (x : V) : m (Q.permute π h x) = m x :=
  ((Q.orbit x _).mpr ⟨π,h,rfl⟩).symm

end Relabel
end Configuration

end ANNS.ChapterIII.SteinCover.Basis
