module

public import Oka.CoordinateSequence
public import Oka.EmbeddedStein
public import Oka.AnalyticStalkValue
public import Oka.LocalBaseParameters

/-! An open coordinate chart identifies sections near a point with analytic germs in the coordinate vector space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Coordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing RingTheory.Sequence
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {I : Type} [Fintype I] {p : Y} {U V : Opens Y}

structure Patch (B : Functions Y) (I : Type) [Fintype I] where
  t : Y → Space I
  model : Presentation B t
  opened : IsOpenMap t

variable (c : Patch B I)

theorem embedding : Topology.IsOpenEmbedding c.t :=
  ⟨c.model.embedding,c.opened.isOpen_range⟩

def model (h : p ∈ U) (a : Coeff B.R U) : Space I → ℂ :=
  (c.model.localRep p U h a).choose

theorem hol (h : p ∈ U) (a : Coeff B.R U) :
    AnalyticAt ℂ (model c h a) (c.t p) :=
  (c.model.localRep p U h a).choose_spec.1

theorem agrees (h : p ∈ U) (a : Coeff B.R U) :
    ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, B.ev ⟨y,hy⟩ a = model c h a (c.t y) :=
  (c.model.localRep p U h a).choose_spec.2

def atPoint (h : p ∈ U) (a : Coeff B.R U) : GermRing I :=
  germAt (model c h a) (c.t p) (hol c h a)

theorem represents (h : p ∈ U) (a : Coeff B.R U) {f : Space I → ℂ}
    (hf : AnalyticAt ℂ f (c.t p)) :
    atPoint c h a = germAt f (c.t p) hf ↔
      ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, B.ev ⟨y,hy⟩ a = f (c.t y) := by
  rw [atPoint,germAt_eq_iff]
  constructor
  · intro e
    filter_upwards [agrees c h a,(embedding c).continuous.continuousAt.eventually e] with y hy he
    intro k
    exact (hy k).trans he
  · intro e
    rw [EventuallyEq,← (embedding c).map_nhds_eq p,Filter.eventually_map]
    filter_upwards [agrees c h a,e,U.isOpen.mem_nhds h] with y hy he k
    exact (hy k).symm.trans (he k)
end Oka.Grauert.Coordinate
