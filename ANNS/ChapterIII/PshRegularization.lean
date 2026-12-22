module

public import ANNS.ChapterIII.PshLocalization
public import Mathlib.Topology.Order.WithTop

/-! # ANNS III.2.86. Upper regularization as a neighborhood limsup, including the value −∞. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Envelope

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
  {W : Set X} {g h : X → WithBot ℝ} {b : WithBot ℝ} {ι : Type*} {F : ι → X → WithBot ℝ}

def BoundedAt (g : X → WithBot ℝ) (x : X) : Prop :=
  ∃ b : WithBot ℝ, ∀ᶠ z in 𝓝 x,g z ≤ b

def reg (g : X → WithBot ℝ) (x : X) : WithBot ℝ := limsup g (𝓝 x)

theorem reg_eq (g : X → WithBot ℝ) (x : X) :
    reg g x = sInf {b | ∀ᶠ z in 𝓝 x,g z ≤ b} := rfl

theorem reg_le (he : ∀ᶠ z in 𝓝 x,g z ≤ b) : reg g x ≤ b :=
  csInf_le (OrderBot.bddBelow _) he

theorem BoundedAt.nonempty (hg : BoundedAt g x) :
    {b | ∀ᶠ z in 𝓝 x,g z ≤ b}.Nonempty := hg

theorem le_reg (hg : BoundedAt g x) (hh : ∀ c, (∀ᶠ z in 𝓝 x,g z ≤ c) → b ≤ c) :
    b ≤ reg g x :=
  le_csInf hg.nonempty hh

theorem majorizes (hg : BoundedAt g x) : g x ≤ reg g x :=
  le_reg hg fun _ h ↦ h.self_of_nhds

theorem reg_lt (hg : BoundedAt g x) :
    reg g x < b ↔ ∃ c < b,∀ᶠ z in 𝓝 x, g z ≤ c := by
  rw [reg_eq,csInf_lt_iff (OrderBot.bddBelow _) hg.nonempty]
  exact exists_congr fun _ ↦ and_comm

theorem upper_at (hg : BoundedAt g x) : UpperSemicontinuousAt (reg g) x := by
  intro b hb
  obtain ⟨c,hc,he⟩ := (reg_lt hg).mp hb
  filter_upwards [eventually_eventually_nhds.mpr he] with z hz using (reg_le hz).trans_lt hc

theorem least (hh : UpperSemicontinuousAt h x)
    (he : g ≤ᶠ[𝓝 x] h) : reg g x ≤ h x := by
  by_contra! h'
  obtain ⟨a,ha,ha'⟩ := exists_between h'
  exact ha'.not_ge (reg_le (by filter_upwards [he,hh a ha] with z hz hz' using hz.trans hz'.le))

theorem fixed (hg : BoundedAt g x) (hh : UpperSemicontinuousAt g x) : reg g x = g x :=
  le_antisymm (least hh (Eventually.of_forall fun _ ↦ le_rfl)) (majorizes hg)

end ANNS.ChapterIII.Plurisubharmonic.Envelope
