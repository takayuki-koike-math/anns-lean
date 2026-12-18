module

public import Oka.NormalizeRing
public import Oka.Graph

/-! An intrinsic local model in an ambient complex vector space, with a two-sided germ inverse. -/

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

/-- A germ of an analytic presentation. The maps u and v are total representatives,
only constrained near p and u p, respectively. -/
structure Param (A : Functions X) (Z : Set V) (u : X → V) (v : V → X) (p : X) : Prop where
  mem : u p ∈ Z
  analytic : AnalyticSetAt Z (u p)
  cont : ContinuousAt u p
  back : Tendsto v (𝓝[Z] (u p)) (𝓝 p)
  left : v (u p) = p
  right : ∀ᶠ z in 𝓝[Z] (u p), u (v z) = z
  represent : ∀ f, Hol A p f ↔ ∃ g : V → ℂ, AnalyticAt ℂ g (u p) ∧ f =ᶠ[𝓝 p] g ∘ u

def Model (A : Functions X) (Z : Set V) (u : X → V) (v : V → X) (p : X) : Prop :=
  ∀ᶠ y in 𝓝 p, Param A Z u v y

variable (m : Model A Z u v p)
include m

theorem Model.atPoint : Param A Z u v p := m.self_of_nhds

theorem Model.near : ∀ᶠ x in 𝓝 p, Model A Z u v x := m.eventually_nhds

theorem Model.forward : Tendsto u (𝓝 p) (𝓝[Z] (u p)) :=
  tendsto_nhdsWithin_iff.mpr ⟨m.atPoint.cont,Filter.Eventually.mono m fun _ t => t.mem⟩

theorem Model.inverse : (v ∘ u) =ᶠ[𝓝 p] id :=
  Filter.Eventually.mono m fun _ t => t.left

theorem Model.regular_iff :
    Hol A p f ↔ FiniteMap.Regular Z (f ∘ v) (u p) := by
  rw [m.atPoint.represent]
  constructor
  · rintro ⟨g,hg,e⟩
    refine ⟨g,hg, eventually_nhdsWithin_iff.mp ?_⟩
    filter_upwards [m.atPoint.back.eventually e,m.atPoint.right] with z he hr
    simp only [Function.comp_apply] at he ⊢
    rw [he,hr]
  rintro ⟨g,hg,e⟩
  refine ⟨g,hg,?_⟩
  filter_upwards [m.forward.eventually (eventually_nhdsWithin_iff.mpr e),m.inverse]
    with y he hy
  simp only [Function.comp_apply,id_eq] at he hy ⊢
  rw [he,hy]
end Oka.Grauert.Normalize
