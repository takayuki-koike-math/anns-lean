module

public import Oka.NormalizeModel

/-! From presentations to ambient germ models and from open subspaces to their original space. -/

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

theorem param_of_presentation [FiniteDimensional ℂ V]
    (h : Presentation A u) (e : Function.LeftInverse v u) (x : X) :
    Param A (range u) u v x := by
  have hr : ∀ᶠ z in 𝓝[range u] (u x), u (v z) = z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨y,rfl⟩ := hz
    rw [e y]
  refine ⟨mem_range_self x,h.analytic x,h.embedding.continuous.continuousAt,
    h.embedding.tendsto_nhds_iff.mpr ?_,e x,hr,fun f => ?_⟩
  · exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (hr.mono fun _ he => he.symm)
  constructor
  · rintro ⟨U,hx,a,ha⟩
    obtain ⟨g,hg,t⟩ := h.localRep x U hx a
    refine ⟨g,hg,?_⟩
    filter_upwards [t,U.isOpen.mem_nhds hx] with y e' hy
    exact (ha ⟨y,hy⟩).symm.trans (e' hy)
  rintro ⟨g,hg,t⟩
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp
    ((h.embedding.continuous.continuousAt (x := x)).eventually hg.eventually_analyticAt)
  let U : Opens X := ⟨s,ho⟩
  obtain ⟨a,ha⟩ := h.pull U g (fun _ hy => hs hy)
  exact (show Hol A x (g ∘ u) from ⟨U,hx,a,ha⟩).congr t.symm

theorem param_of_open {j : U → V} {k : V → U} {x : U}
    (h : Param (onOpen A U) Z j k x) (hu : ∀ y : U, u y = j y) :
    Param A Z u (Subtype.val ∘ k) x.val := by
  have nh : Filter.map (Subtype.val : U → X) (𝓝 x) = 𝓝 x.val := U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x
  have eq : u ∘ (Subtype.val : U → X) = j := funext hu
  refine ⟨hu x ▸ h.mem,?_,?_,?_,?_,?_,fun f => ?_⟩
  · rw [hu]; exact h.analytic
  · change Tendsto u (𝓝 x.val) (𝓝 (u x.val))
    rw [← nh,hu,tendsto_map'_iff,eq]
    exact h.cont
  · rw [hu]
    exact (continuous_subtypeVal.tendsto x).comp h.back
  · rw [hu,Function.comp_apply,h.left]
  · rw [hu]
    exact h.right.mono fun z he => (hu (k z)).trans he
  rw [← hol_onOpen, h.represent]
  simp only [Filter.EventuallyEq,← nh,eventually_map,Function.comp_apply,hu]
end Oka.Grauert.Normalize
