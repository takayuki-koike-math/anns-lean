module

public import Oka.NormalizeRegularHomeomorph

/-! Compose the witnessing filters to realize a limit of branches by a filter of regular points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}

/-- Follow a filter of branches by their own witnessing filters of regular points. -/
def follow (F : Filter (Branch A)) : Filter X := F.bind Branch.approach

theorem eventually_follow {F : Filter (Branch A)} {P : X → Prop}
    (h : ∀ᶠ w in F, ∀ᶠ x in w.approach, P x) : ∀ᶠ x in follow F, P x :=
  Filter.mem_bind.mpr ⟨_,h,fun _ hw => hw⟩

theorem follow_neBot (F : Filter (Branch A)) [NeBot F] : (follow F).NeBot := by
  rw [neBot_iff]
  intro e
  have k : (∅ : Set X) ∈ F.bind Branch.approach :=
    show (∅ : Set X) ∈ follow F by rw [e]; exact Filter.mem_bot
  obtain ⟨t,ht,h⟩ := Filter.mem_bind.mp k
  obtain ⟨w,hw⟩ := Filter.nonempty_of_mem ht
  exact Filter.empty_notMem _ (h w hw)

variable {F : Filter (Branch A)}

theorem follow_le (h : Tendsto Branch.base F (𝓝 p)) : follow F ≤ 𝓝[reg A] p := by
  refine le_inf ?_ (le_principal_iff.mpr (eventually_follow (Eventually.of_forall
    fun w => w.to_reg)))
  intro D hD
  refine eventually_follow (P := fun x => x ∈ D) ?_
  filter_upwards [h.eventually ((show ∀ᶠ x in 𝓝 p, x ∈ D from hD).eventually_nhds)] with w hw
  exact Filter.Eventually.filter_mono w.to_base hw

theorem follow_limit (e : Tendsto Branch.base F (𝓝 p)) (hf : Weak A p f)
    {c : ℂ} (h : Tendsto (fun w => w.val f) F (𝓝 c)) :
    Tendsto f (follow F) (𝓝 c) := by
  apply tendsto_nhds.mpr
  intro D ho hc
  apply eventually_follow
  filter_upwards [h.eventually (ho.eventually_mem hc),e.eventually hf.near] with w hw t
  exact (w.tends t).eventually (ho.eventually_mem hw)
end Oka.Grauert.Normalize
