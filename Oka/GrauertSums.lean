module

public import Oka.GrauertL1

/-! Summation against a bounded sequence in a complete family of seminorms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Summation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A : Type} [Ring A]
variable {H : Type} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [T2Space H]
variable {S : Gauge A}


structure Probes (H : Type) [AddCommGroup H] [TopologicalSpace H] where
  ι : Type
  T : ι → Type
  ng : ∀ i, NormedAddCommGroup (T i)
  complete : ∀ i, CompleteSpace (T i)
  j : H →+ ∀ i, T i
  emb : Topology.IsClosedEmbedding j

attribute [instance] Probes.ng Probes.complete

variable (D : Probes H) (f : ℕ → A →+ H)

def Bounded (S : Gauge A) : Prop :=
  ∀ i : D.ι, ∃ (l : S.ι) (c : ℝ), 0 ≤ c ∧ ∀ n a, ‖D.j (f n a) i‖ ≤ ‖S.j a l‖ * c

namespace Bounded
variable {D f}
variable (h : Bounded D f S)
include h

omit [IsTopologicalAddGroup H] [T2Space H] in
theorem exists_sum (x : S.Space) : ∃ y, HasSum (fun n => f n (S.coeff n x)) y := by
  have ha (i : D.ι) : Summable (fun n => D.j (f n (S.coeff n x)) i) := by
    obtain ⟨l,c,_,he⟩ := h i
    exact Summable.of_norm_bounded ((S.total x l).summable.mul_right c) (fun n => he n _)
  let y (i) := ∑' n, D.j (f n (S.coeff n x)) i
  let u (t : Finset ℕ) := ∑ n ∈ t, f n (S.coeff n x)
  have ht : Tendsto (D.j ∘ u) atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Function.comp_apply,u,map_sum,Finset.sum_apply] using
      (show Tendsto (fun t : Finset ℕ => ∑ n ∈ t, D.j (f n (S.coeff n x)) i) atTop (𝓝 (y i))
        from (ha i).hasSum)
  obtain ⟨v,hv⟩ := D.emb.isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall fun t => ⟨u t,rfl⟩)
  exact ⟨v,D.emb.tendsto_nhds_iff.mpr (hv ▸ ht)⟩

def sum : S.Space →+ H where
  toFun x := (h.exists_sum x).choose
  map_zero' := HasSum.unique (h.exists_sum 0).choose_spec (by
    simp only [map_zero]; exact hasSum_zero)
  map_add' x y := HasSum.unique (h.exists_sum _).choose_spec (by
    simp only [map_add]
    exact (h.exists_sum x).choose_spec.add (h.exists_sum y).choose_spec)

theorem computes (x : S.Space) : HasSum (fun n => f n (S.coeff n x)) (h.sum x) :=
  (h.exists_sum x).choose_spec

theorem estimate (x : S.Space) (i : D.ι) (l : S.ι) (c : ℝ)
    (he : ∀ n a, ‖D.j (f n a) i‖ ≤ ‖S.j a l‖ * c) :
    ‖D.j (h.sum x) i‖ ≤ ‖x.val l‖ * c := by
  let g : H →+ D.T i := (Pi.evalAddMonoidHom _ i).comp D.j
  have hg : Continuous g := (continuous_apply i).comp D.emb.continuous
  have hs := (h.computes x).map g hg
  apply le_of_tendsto_of_tendsto' (Filter.Tendsto.norm hs) ((S.total x l).mul_right c)
  intro t
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => he n _))

theorem continuous : Continuous h.sum := by
  apply D.emb.continuous_iff.mpr
  apply continuous_pi
  intro i
  obtain ⟨l,c,hc,he⟩ := h i
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Continuous (fun y : S.Space => dist (y.val l) (x.val l) * c) :=
    (((continuous_apply l).comp continuous_subtypeVal).dist continuous_const).mul continuous_const
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
    (show dist (x.val l) (x.val l) * c < ε by simpa using hε))] with y hy
  have hle := h.estimate (y-x) i l c he
  rw [map_sub,map_sub,Pi.sub_apply] at hle
  rw [dist_eq_norm] at hy ⊢
  exact hle.trans_lt hy

end Bounded

end Oka.Grauert.Summation
