module

public import Oka.HilbertSamuelDiagram
public import Oka.HilbertSamuelGreedy

/-! A translation-compatible priority, taking higher degree first inside each finite truncation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}

open OrderDual

def key (t : Term d r) : Lex (ℕᵒᵈ × Lex (Fin r × Lex (Fin d → ℕ))) :=
  toLex (toDual (deg t),toLex (t.1,toLex t.2))

theorem key_inj : Function.Injective (key (d := d) (r := r)) := by
  intro a b h
  have e := congrArg Prod.snd (toLex.injective h)
  have u := toLex.injective e
  exact Prod.ext (congrArg Prod.fst u) (toLex.injective (congrArg Prod.snd u))

theorem key_lt (s t : Term d r) :
    key s < key t ↔ deg t < deg s ∨ deg s = deg t ∧
      (s.1 < t.1 ∨ s.1 = t.1 ∧ toLex s.2 < toLex t.2) := by
  simp only [key,Prod.Lex.toLex_lt_toLex,toDual_lt_toDual,toDual_inj]

def shift (a : Fin d → ℕ) (t : Term d r) : Term d r := (t.1,t.2 + a)

theorem shift_deg (a : Fin d → ℕ) (t : Term d r) :
    deg (shift a t) = deg t + ∑ j, a j := by
  simp only [deg,shift,Pi.add_apply,Finset.sum_add_distrib]

theorem shift_one (i : Fin d) (t : Term d r) :
    deg (shift (Pi.single i 1) t) = deg t + 1 := by
  rw [shift_deg]
  simp [Pi.single_apply]

theorem shift_key (a : Fin d → ℕ) {s t : Term d r} (h : key s < key t) :
    key (shift a s) < key (shift a t) := by
  rw [key_lt,shift_deg,shift_deg]
  rcases (key_lt s t).mp h with e|⟨e,l|⟨u,l⟩⟩
  · exact Or.inl (add_lt_add_left e _)
  · exact Or.inr ⟨congrArg (· + _) e,Or.inl l⟩
  · refine Or.inr ⟨congrArg (· + _) e,Or.inr ⟨u,?_⟩⟩
    change toLex (s.2 + a) < toLex (t.2 + a)
    rw [toLex_add,toLex_add]
    exact add_lt_add_left l _
end Oka.Grauert.HilbertSamuel
