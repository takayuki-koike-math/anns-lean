module

public import ANNS.ChapterIII.UniformLogBound

/-! # ANNS III.2.102. Finiteness of the supremum near every component on which the potential is not identically minus infinity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

variable [NormedSpace ℂ E]

/-- The local condition. The finite locus is dense in some open neighbourhood. -/
def Valid (u : E → WithBot ℝ) (x : E) : Prop :=
  ∃ D : Set E,IsOpen D ∧ x ∈ D ∧ Psh D u ∧ D ⊆ closure {z | u z ≠ ⊥}

theorem Valid.zero (h : Valid u x) : 0 ∈ rates u x := by
  obtain ⟨D,ho,hx,hu,_⟩ := h
  exact ⟨le_rfl,zero_rate hu.upper (ho.mem_nhds hx)⟩

variable [Nontrivial E]

theorem Valid.near (h : Valid u x) (hr : 0 < r) :
    ∃ y ∈ ball x r,y ≠ x ∧ u y ≠ ⊥ := by
  obtain ⟨D,ho,hx,_,hd⟩ := h
  have he : ∀ᶠ y in 𝓝[≠] x,y ∈ D ∩ ball x r :=
    mem_nhdsWithin_of_mem_nhds (inter_mem (ho.mem_nhds hx) (ball_mem_nhds x hr))
  obtain ⟨y,⟨hy,hy'⟩,he'⟩ := (he.and self_mem_nhdsWithin).exists
  obtain ⟨z,⟨hz,hn⟩,hs⟩ := _root_.mem_closure_iff.mp (hd hy)
    (ball x r ∩ {x}ᶜ) (isOpen_ball.inter isClosed_singleton.isOpen_compl) ⟨hy',he'⟩
  exact ⟨z,hz,hn,hs⟩

omit [Nontrivial E] in
theorem Window.ceiling (hw : Window D u x r M) (ho : IsOpen D) (hu : Psh D u)
    (hy : y ∈ ball x r) (he : y ≠ x) (hf : u y ≠ ⊥) (hc : Rate u x c) :
    c ≤ (M - (u y).unbot hf) / (Real.log (r ^ 2) - logSqDist x y) := by
  have h := hw.bound ho hu hc (ball_subset_closedBall hy) he
  have hd := sub_pos.mpr (log_lt he (mem_ball_iff_norm.mp hy))
  rw [le_div_iff₀ hd]
  have ht : (u y).unbot hf ≤ M - c * (Real.log (r ^ 2) - logSqDist x y) :=
    WithBot.coe_le_coe.mp (by rw [WithBot.coe_unbot]; exact h)
  linarith

theorem Valid.finite (h : Valid u x) : BddAbove (rates u x) := by
  obtain ⟨D,ho,hx,hu,_⟩ := id h
  obtain ⟨r,M,hw⟩ := window hu (ho.mem_nhds hx)
  obtain ⟨y,hy,he,hf⟩ := h.near hw.radius
  exact ⟨_,fun _ hc ↦ hw.ceiling ho hu hy he hf hc.2⟩

theorem Rate.le (hc : Rate u x c) (hn : 0 ≤ c) (h : Valid u x) : c ≤ number u x :=
  le_csSup h.finite ⟨hn,hc⟩

theorem Valid.nonneg (h : Valid u x) : 0 ≤ number u x :=
  h.zero.2.le le_rfl h

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
