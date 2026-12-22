module

public import ANNS.ChapterIII.PoleSubmean

/-! # ANNS III.2.94. Upper bounds for the whole family and recovery wherever the barrier is finite. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open MeasureTheory

variable {E L T : Set X} {φ ψ : X → WithBot ℝ}

open Plurisubharmonic.Envelope

namespace Removal

variable {C b : ℝ}

theorem scale_nonpos {a : WithBot ℝ} (ha : a ≤ 0) (t : Parameter) :
    scale t.val a ≤ 0 := by
  cases a with
  | bot => simp [scale]
  | coe r =>
    change (r:WithBot ℝ) ≤ (↑(0:ℝ) : WithBot ℝ) at ha
    exact WithBot.coe_le_coe.mpr (mul_nonpos_of_nonneg_of_nonpos
      (le_of_lt t.property) (WithBot.coe_le_coe.mp ha))

theorem small_scalars {a d p : WithBot ℝ} (hp : p ≠ ⊥)
    (h : ∀ t : Parameter, a + scale t.val p ≤ d) : a ≤ d := by
  obtain ⟨p,rfl⟩ := WithBot.ne_bot_iff_exists.mp hp
  cases a with
  | bot => exact bot_le
  | coe b =>
    have hh (t : Parameter) : (↑(b+t.val*p) : WithBot ℝ) ≤ d := by
      rw [WithBot.coe_add]
      exact h t
    obtain ⟨d,rfl⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le (hh ⟨1,one_pos⟩)))
    have hl : Tendsto (fun s : ℝ ↦ b+s*p) (𝓝[>] 0) (𝓝 b) := by
      simpa using (show Continuous (fun s : ℝ ↦ b+s*p) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    exact WithBot.coe_le_coe.mpr (le_of_tendsto hl
      ((eventually_mem_nhdsWithin).mono fun s hs ↦ WithBot.coe_le_coe.mp (hh ⟨s,hs⟩)))

omit [TopologicalSpace X] in
theorem family_le (hn : φ x ≤ 0) (E : Set X) (u : X → WithBot ℝ) (t : Parameter) :
    family E u φ t x ≤ cut E u x :=
  (add_le_add le_rfl (scale_nonpos hn t)).trans_eq (add_zero _)

theorem locally_bounded (ho : IsOpen U) (hn : ∀ y ∈ U, φ y ≤ 0)
    (hb : ∀ y ∈ U, cut E u y ≤ C) : LocallyBounded U (family E u φ) := by
  intro x hx
  exact ⟨C,(ho.eventually_mem hx).mono fun z hz t ↦ (family_le (hn z hz) _ _ t).trans (hb z hz)⟩

theorem recover (hc : IsClosed E) (hu : A.PshOn u Eᶜ) (ho : IsOpen U)
    (hn : ∀ y ∈ U, φ y ≤ 0) (hb : ∀ y ∈ U, cut E u y ≤ C)
    (hx : x ∈ U \ E) (hf : φ x ≠ ⊥) : envelope (family E u φ) x = u x := by
  apply le_antisymm
  · apply least (hu x hx.2).upper
    filter_upwards [ho.mem_nhds hx.1,hc.isOpen_compl.mem_nhds hx.2] with z hz hz'
    exact ciSup_le fun t ↦ (family_le (hn z hz) E u t).trans_eq (cut_out hz')
  rw [← cut_out (u := u) hx.2]
  exact small_scalars hf ((locally_bounded ho hn hb).le hx.1)

end Removal

end Atlas

end ANNS.ChapterIII.ComplexGeometry
