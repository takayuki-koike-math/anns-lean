module

public import ANNS.ChapterI.PuncturedPotential

/-! # I.8.66. Closedness of the harmonic graph, including limits over all missing points. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.HarmonicGraph

open InnerProductSpace
open scoped InnerProductSpace Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def pad (S : Finset E) (x : E) : E × ℝ := (0,potential S x)

theorem pad_smooth (S : Finset E) : ContDiffOn ℝ ∞ (pad S) (punctured S) :=
  fun x hx ↦ (contDiffAt_const.prodMk (potential_smooth S (x:=x) hx)).contDiffWithinAt

theorem graph_closed (S : Finset E) (hn : 2 ≤ Module.finrank ℝ E) :
    IsClosed (range (graph (punctured S) (pad S))) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hy
  choose w hw using hz
  let v (i : ℕ) := (w i).val
  have h₁ : Tendsto v atTop (𝓝 y.1) := ht.fst_nhds.congr
    (fun i ↦ congrArg Prod.fst (hw i).symm)
  have h₂ : Tendsto (fun i ↦ potential S (v i)) atTop (𝓝 y.2.2) :=
    ht.snd_nhds.snd_nhds.congr (fun i ↦ congrArg (fun t ↦ t.2.2) (hw i).symm)
  have h₃ : Tendsto (fun _ : ℕ ↦ (0:E)) atTop (𝓝 y.2.1) :=
    ht.snd_nhds.fst_nhds.congr (fun i ↦ congrArg (fun t ↦ t.2.1) (hw i).symm)
  have hx : y.1 ∉ S := by
    intro hx
    have hh := potential_escape S hn hx h₁ (fun i ↦ (w i).property)
    obtain ⟨i,hi,hi'⟩ := ((hh.eventually (eventually_ge_atTop (y.2.2+1))).and
      (h₂.eventually (gt_mem_nhds (lt_add_one y.2.2)))).exists
    exact (not_lt_of_ge hi) hi'
  refine ⟨⟨y.1,hx⟩,Prod.ext rfl (Prod.ext (tendsto_nhds_unique tendsto_const_nhds h₃) ?_)⟩
  exact tendsto_nhds_unique ((potential_smooth S hx).continuousAt.tendsto.comp h₁) h₂

end ANNS.HarmonicGraph
