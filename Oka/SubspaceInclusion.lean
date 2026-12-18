module

public import Oka.RestrictionRightExact
public import Oka.SteinFactorEmbedding
public import Oka.SteinFactorCharts
public import Oka.SteinClosed

/-! The induced functions make the inclusion holomorphic. Its ring map is compatible with any ambient thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

variable (B E)

def holomorphic : Map (B.induced E) B (inclusion E) where
  ringMap := map (unthick B) E
  ev := by intro U a x; rfl

variable {B}

def lift : Layers.Lift (unthick (B.induced E)) D (holomorphic B E) where
  σ := map D E
  square _ _ := rfl

def piece (U : Opens Y) : TopCat.of (cut E U) ⟶ TopCat.of U :=
  Locality.part (inclusion E) U

def holomorphicPiece (B : Functions Y) (U : Opens Y) :
    Map (onOpen (B.induced E) (cut E U)) (onOpen B U) (piece E U) :=
  Locality.sub_map (holomorphic B E) U

theorem piece_embedding (U : Opens Y) : Topology.IsEmbedding (piece E U) := by
  apply (Topology.IsEmbedding.of_comp_iff
    (g := (Subtype.val : U → Y)) Topology.IsEmbedding.subtypeVal).mp
  exact (Topology.IsEmbedding.subtypeVal (p := fun y => y ∈ E)).comp
    (Topology.IsEmbedding.subtypeVal (p := fun x : E => x ∈ cut E U))

theorem piece_range (U : Opens Y) :
    Set.range (piece E U) = {x : U | x.val ∈ E} := by
  ext x
  exact ⟨by rintro ⟨y,rfl⟩; exact y.val.property,
    fun h => ⟨⟨⟨x.val,h⟩,x.property⟩,rfl⟩⟩
end Oka.Grauert.Restriction


