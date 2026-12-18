module

public import Oka.RelativeFlatnessFinite
public import Oka.AnalyticSpaceCoordinatesChart
public import Oka.AnalyticSpaceGraph

/-! Graph factorization of an arbitrary map on any embeddable source through a flat family with regular fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt
variable {g : Y ⟶ Z}

theorem closed_nonflat (h : ClosedImmersion f) (a : RegularFamily g) (m : Coherent X.R M) :
    AnalyticSubset X.A (nonflat (f ≫ g) M) := by
  have e := UnitMap.finite_of_injective f h.proper h.closed.injective
  have b := regular_nonflat a (Split.direct_coherent m f h.proper)
  rw [finite_nonflat f g M e] at b
  simpa only [Set.preimage_image_eq _ h.closed.injective] using analytic_preimage f.hol b

theorem graph_factor {j : X ⟶ Z} (h : ClosedImmersion j) (f : X ⟶ Y) :
    ∃ (U : Opens (ProductPatch.space Z Y)) (l : X ⟶ OpenPart.space U),
      ClosedImmersion l ∧ l ≫ OpenPart.inclusion U ≫ ProductPatch.right Z Y = f := by
  let p := ProductPatch.pair j f
  let q := ProductPatch.left Z Y
  have a : p ≫ q = j := ProductPatch.pair_left _ _
  have e : Topology.IsEmbedding p.base := by
    apply Topology.IsEmbedding.of_comp p.base.hom.continuous q.base.hom.continuous
    rw [show q.base ∘ p.base = j.base from funext (base_apply a)]
    exact h.closed.isEmbedding
  have d : ∀ x : X, Function.Surjective ((p ≫ q).stalkMap x) := by
    rw [a]
    exact h.onto
  have t (x : X) : Function.Surjective (p.stalkMap x) := by
    intro w
    obtain ⟨v,rfl⟩ := d x w
    exact ⟨_,(comp_stalk p q x v).symm⟩
  obtain ⟨U,l,hc,b⟩ := closed_into_open p e t
  exact ⟨U,l,hc,by rw [← Category.assoc,b]; exact ProductPatch.pair_right _ _⟩
end Oka.Grauert.AnalyticSpace.RelativeFlatness
