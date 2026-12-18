module

public import Oka.HilbertSamuelSuccessor

/-! Realization of the Hilbert--Samuel function by a lower diagram from parameters and any lifts of residue generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
open Submodule
variable {d r n k : ℕ}
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {I : Ideal R} {x : Fin d → R} {w : Fin r → V}
variable [Module ℂ R] [Module ℂ V] [IsScalarTower ℂ R V]

theorem start (I : Ideal R) : adic I V 0 = ⊤ := by
  rw [adic,pow_zero,Ideal.one_eq_top,Submodule.top_smul]
  rfl

theorem order_reverse (I : Ideal R) : Antitone (adic I V) := by
  intro n m h y e
  exact (Submodule.smul_mono (Ideal.pow_le_pow_right h : I ^ m ≤ I ^ n)
    (le_refl (⊤ : Submodule R V))) e

theorem initial (x : Fin d → R) (b : span ℂ (range ((adic I V 1).mkQ ∘ w)) = ⊤) :
    adic I V 0 ≤ rows x w 0 ⊔ adic I V 1 := by
  rw [Set.range_comp,← Submodule.map_span,map_mkQ_eq_top] at b
  apply le_trans le_top
  rw [← b,sup_comm]
  refine sup_le_sup (span_mono ?_) le_rfl
  rintro _ ⟨i,rfl⟩
  refine ⟨(i,0),?_,?_⟩
  · simp [deg]
  · simp [column,value]

theorem adic_layers (l : Ideal.span (range x) = I)
    (b : span ℂ (range ((adic I V 1).mkQ ∘ w)) = ⊤) :
    Layers (adic I V) (column x w) := by
  refine ⟨start I,order_reverse I,fun t => ?_,fun k => ?_⟩
  · change value x t.2 • w t.1 ∈ I ^ (∑ j, t.2 j) • (⊤ : Submodule R V)
    exact Submodule.smul_mem_smul (homogeneous l t.2) Submodule.mem_top
  · induction k with
    | zero => exact initial x b
    | succ k ih => exact successor l ih

theorem adic_realized (l : Ideal.span (range x) = I)
    (b : span ℂ (range ((adic I V 1).mkQ ∘ w)) = ⊤) :
    Realized d r (fun n => Module.finrank ℂ (V ⧸ adic I V (n+1))) :=
  realized (adic_layers l b) (translates l w)
end Oka.Grauert.HilbertSamuel
