module

public import Oka.AnalyticFiltrationGeneral
public import Oka.RelativeFlatnessReducedPatch

/-! A stratum as an open subspace of the reduced closed space carried by its level. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Constructible
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}

structure Stratum (X : AnalyticSpace) (E L : Set X) where
  ambient : AnalyticSpace
  inclusion : ambient ⟶ X
  closed : ClosedImmersion inclusion
  covers : range inclusion.base = E
  reduced : ∀ z : ambient, IsReduced (ambient.LocalRing z)
  domain : Opens ambient
  image : inclusion.base '' (domain : Set ambient) = L

namespace Stratum
variable (A : Stratum X E L)

abbrev space := OpenPart.space A.domain
def map : A.space ⟶ X := OpenPart.inclusion A.domain ≫ A.inclusion

theorem reduced_space (x : A.space) : IsReduced (A.space.LocalRing x) :=
  RelativeFlatness.open_reduced A.reduced A.domain x

theorem range_map : Set.range A.map.base = L :=
  (Set.range_comp A.inclusion.base (OpenPart.inclusion A.domain).base).trans
    ((congrArg (Set.image A.inclusion.base) (OpenPart.range A.domain)).trans A.image)

theorem embedding : Topology.IsEmbedding A.map.base :=
  A.closed.closed.isEmbedding.comp A.domain.isOpen.isOpenEmbedding_subtypeVal.isEmbedding

theorem locally (t : ∀ z ∈ A.domain, ∀ᶠ w in 𝓝 z,
    H (A.inclusion.base w) = H (A.inclusion.base z)) :
    ∀ x ∈ L, ∀ᶠ y in 𝓝 x, y ∈ E → H y = H x := by
  intro x hx
  obtain ⟨z,k,rfl⟩ := A.image.ge hx
  have w := t z k
  rw [A.closed.closed.isEmbedding.isInducing.nhds_eq_comap,Filter.eventually_comap] at w
  filter_upwards [w] with y e h
  obtain ⟨a,rfl⟩ := A.covers.ge h
  exact e a rfl
end Stratum
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
