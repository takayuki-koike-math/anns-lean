module

public import Oka.NormalizeEquations

/-! Coordinates given by base coordinates and finitely many weak values; the proper pairing principle. -/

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

/-- All coordinates are taken on the same branch. -/
def coordinates (u : X → V) (G : I → X → ℂ) (w : Branch A) : V × (I → ℂ) :=
  (u w.base,fun i => w.val (G i))

def chartMap (A : Functions X) (U : Opens X) (u : X → V) (G : I → X → ℂ) :
    pre (projection A) U → V × (I → ℂ) :=
  fun z => coordinates u G z.val

theorem coordinates_cont (m : Param A Z u v w.base) (t : Frame A G w.base) :
    ContinuousAt (coordinates (A := A) u G) w :=
  (m.cont.comp (continuous_base A).continuousAt).prodMk_nhds
    (continuousAt_pi.mpr fun i => continuous_val (t.weak i))

theorem chart_cont (h : ∀ x : U, Param A Z u v x) (t : ∀ x : U, Frame A G x) :
    Continuous (chartMap A U u G) := by
  rw [continuous_iff_continuousAt]
  intro z
  let x : U := ⟨z.val.base,z.property⟩
  exact (coordinates_cont (w := z.val) (h x) (t x)).comp continuous_subtypeVal.continuousAt

theorem pairing {L : Type} [TopologicalSpace L]
    [T2Space Y] [LocallyCompactSpace Y] [T2Space L] [LocallyCompactSpace L]
    {k : X → Y} {r : X → L} (h : IsProperMap k) (j : Continuous r)
    (t : ∀ x y, k x = k y → r x = r y → x = y) :
    Topology.IsClosedEmbedding (fun x => (k x,r x)) := by
  have c := h.continuous.prodMk j
  have i : IsProperMap (fun x => (k x,r x)) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨c,fun K hK => ?_⟩
    exact (h.isCompact_preimage (hK.image continuous_fst)).of_isClosed_subset
      (hK.isClosed.preimage c) (fun _ hx => ⟨_,hx,rfl⟩)
  exact Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨c,fun x y e => t x y (congrArg Prod.fst e) (congrArg Prod.snd e),i.isClosedMap⟩
end Oka.Grauert.Normalize
