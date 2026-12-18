module

public import Oka.NormalizeCoordinates
public import Oka.OpenAtlas

/-! Embedding by a uniform frame and base coordinates, including local closedness of the image. -/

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
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

variable [T2Space X] [LocallyCompactSpace X]

theorem chart_embedding (h : ∀ x : U, Param A Z u v x)
    (t : ∀ x : U, Frame A G x) : Topology.IsEmbedding (chartMap A U u G) := by
  let _ := U.isOpen.locallyCompactSpace
  let k := Locality.part (projection A) U
  let r : pre (projection A) U → (I → ℂ) := fun z i => z.val.val (G i)
  have kr : IsProperMap k := Locality.sub_proper (f := projection A) (proper A) U
  have rc : Continuous r := continuous_snd.comp (chart_cont h t)
  have e : Topology.IsClosedEmbedding (fun z => (k z,r z)) := by
    apply pairing kr rc
    intro x y ex ey
    exact Subtype.ext ((t (k x)).separates rfl (congrArg Subtype.val ex.symm) (congrFun ey))
  exact ((param_embedding h).prodMap (Topology.IsEmbedding.id (X := I → ℂ))).comp e.isEmbedding

theorem chart_closed_near (h : ∀ x : U, Param A Z u v x) (t : ∀ x : U, Frame A G x)
    (y : pre (projection A) U) :
    ∀ᶠ z in 𝓝 (chartMap A U u G y),
      z ∈ closure (range (chartMap A U u G)) → z ∈ range (chartMap A U u G) := by
  let _ := (pre (projection A) U).isOpen.locallyCompactSpace
  exact closure_embedding (chart_embedding h t) y
end Oka.Grauert.Normalize
