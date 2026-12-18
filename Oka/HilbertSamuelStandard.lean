module

public import Oka.HilbertSamuelOrder

/-! Standard terms in a filtered vector space. Multiplication compatibility forces a lower diagram. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
open Submodule
variable {d r n k : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {P : ℕ → Submodule ℂ V} {v : Term d r → V}

def before (t : Term d r) : Set (Term d r) := {s | key s < key t}

def standard (P : ℕ → Submodule ℂ V) (v : Term d r → V) : Set (Term d r) :=
  {t | v t ∉ span ℂ (v '' before t) ⊔ P (deg t + 1)}

def Translates (P : ℕ → Submodule ℂ V) (v : Term d r → V) : Prop :=
  ∀ a : Fin d → ℕ, ∃ f : V →ₗ[ℂ] V, (∀ t, f (v t) = v (shift a t)) ∧
    ∀ k, (P k).map f ≤ P (k + ∑ i, a i)

theorem standard_down (h : Translates P v) : Down (standard P v) := by
  intro i b a l j
  obtain ⟨c,rfl⟩ := exists_add_of_le l
  obtain ⟨f,e,t⟩ := h c
  have u (s : Term d r) : (span ℂ (v '' before s) ⊔ P (deg s + 1)).map f ≤
      span ℂ (v '' before (shift c s)) ⊔ P (deg (shift c s) + 1) := by
    rw [Submodule.map_sup,Submodule.map_span,shift_deg,add_right_comm (deg s) (∑ i, c i)]
    refine sup_le_sup (span_mono ?_) (t _)
    rintro _ ⟨_,⟨z,w,rfl⟩,rfl⟩
    exact ⟨_,shift_key c w,(e z).symm⟩
  intro g
  apply j
  have y := u (i,a) (Submodule.mem_map_of_mem (f := f) g)
  rw [e] at y
  exact y

structure Layers (P : ℕ → Submodule ℂ V) (v : Term d r → V) : Prop where
  start : P 0 = ⊤
  anti : Antitone P
  order : ∀ t, v t ∈ P (deg t)
  layer : ∀ k, P k ≤ span ℂ (v '' {t | deg t = k}) ⊔ P (k+1)

theorem Layers.into (h : Layers P v) {Q : Submodule ℂ V}
    (l : k ≤ n+1) (a : P (n+1) ≤ Q)
    (b : ∀ t, k ≤ deg t → deg t ≤ n → v t ∈ Q) : P k ≤ Q := by
  induction l using Nat.decreasingInduction with
  | self => exact a
  | of_succ k i ih =>
    refine (h.layer k).trans (sup_le (span_le.mpr ?_) (ih (fun t p => b t (Nat.le_of_succ_le p))))
    rintro _ ⟨t,e,rfl⟩
    exact b t (le_of_eq (Eq.symm e)) (le_trans (le_of_eq e) (Nat.le_of_lt_succ i))
end Oka.Grauert.HilbertSamuel
