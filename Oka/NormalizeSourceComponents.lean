module

public import Oka.NormalizeNormalizedSource

/-! The component map after normalizing the source is surjective. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

def sourceFibre (B : Functions Y) (j : TopCat.of Y ⟶ TopCat.of X) (p : X) :
    Fiber (projection B ≫ j) p → Fiber j p :=
  fun y => ⟨y.val.base,y.property⟩

theorem sourceFibre_cont (B : Functions Y) (j : TopCat.of Y ⟶ TopCat.of X) (p : X) :
    Continuous (sourceFibre B j p) :=
  ((continuous_base B).comp continuous_subtypeVal).subtype_mk _

theorem sourceFibre_onto (b : Atlas B) (j : TopCat.of Y ⟶ TopCat.of X) (p : X) :
    Function.Surjective (sourceFibre B j p) := by
  intro y
  have i : j (lift b y.val).base = p := (congrArg j (base_lift b y.val)).trans y.property
  exact ⟨⟨lift b y.val,i⟩,Subtype.ext (base_lift b _)⟩

def sourceComponents (B : Functions Y) (j : TopCat.of Y ⟶ TopCat.of X) (p : X) :
    ConnectedComponents (Fiber (projection B ≫ j) p) → ConnectedComponents (Fiber j p) :=
  (sourceFibre_cont B j p).connectedComponentsMap

theorem sourceComponents_mk (y : Fiber (projection B ≫ j) p) :
    sourceComponents B j p (ConnectedComponents.mk y) = ConnectedComponents.mk (sourceFibre B j p y) :=
  Continuous.connectedComponentsMap_mk _ _

theorem sourceComponents_onto (b : Atlas B) (j : TopCat.of Y ⟶ TopCat.of X) (p : X) :
    Function.Surjective (sourceComponents B j p) := by
  intro c
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨z,rfl⟩ := sourceFibre_onto b j p y
  exact ⟨_,sourceComponents_mk z⟩
end Oka.Grauert.Normalize
