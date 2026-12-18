module

public import Oka.NormalizeExists

/-! The local representatives are actual embeddings on any open set where the pointwise data hold. -/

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

variable (h : ∀ x : U, Param A Z u v x)
include h

theorem param_embedding :
    Topology.IsEmbedding (fun x : U => u x) := by
  let j : U → V := fun x => u x
  have e (x : U) : v (j x) = x := (h x).left
  refine ⟨Topology.isInducing_iff_nhds.mpr ?_,fun x y t => Subtype.ext
    ((e x).symm.trans ((congrArg v t).trans (e y)))⟩
  intro x
  apply le_antisymm (tendsto_iff_comap.mp ((h x).cont.tendsto.comp (continuous_subtypeVal.tendsto x)))
  have i : Tendsto j (comap j (𝓝 (u x))) (𝓝[Z] (u x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap,Eventually.of_forall fun y => (h y).mem⟩
  have k : Tendsto (Subtype.val : U → X) (comap j (𝓝 (u x))) (𝓝 x.val) :=
    ((h x).back.comp i).congr' (Eventually.of_forall e)
  have z := (show Tendsto id (comap j (𝓝 (u x))) (𝓝 x) from
    Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr k)
  rw [Filter.Tendsto,Filter.map_id] at z
  exact z

theorem param_range (x : U) :
    ∀ᶠ z in 𝓝 (u x), z ∈ range (fun y : U => u y) ↔ z ∈ Z := by
  have a := (h x).back.eventually (U.isOpen.eventually_mem x.property)
  filter_upwards [eventually_nhdsWithin_iff.mp a,
    eventually_nhdsWithin_iff.mp (h x).right] with z hz e
  exact ⟨by rintro ⟨y,rfl⟩; exact (h y).mem,fun k => ⟨⟨v z,hz k⟩,e k⟩⟩

theorem param_analytic (x : U) :
    AnalyticSetAt (range (fun y : U => u y)) (u x) := by
  obtain ⟨n,g,hg,t⟩ := (h x).analytic
  exact ⟨n,g,hg, (param_range h x).and t |>.mono fun _ e => e.1.trans e.2⟩
end Oka.Grauert.Normalize
