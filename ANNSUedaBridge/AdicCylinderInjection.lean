module

public import ANNSUedaBridge.AdicCylinderSeries
public import Oka.Noetherian
public import Mathlib.RingTheory.Filtration

/-! # ANNS IV.2.20. Krull intersection for the ring of germs and the transverse completion -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open scoped Classical
namespace Cylinder
open Oka (HolGerm)
open Oka.HolGerm Oka.Preparation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

open FormalPrinciple.Change.Tower

theorem proper (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    (Ideal.span {w V}) ≠ ⊤ := by
  intro e
  have h : (1 : Ring V) ∈ Ideal.span {w V} := by rw [e];trivial
  obtain ⟨a,b⟩ := Ideal.mem_span_singleton.mp h
  have g := congrArg (base V) b
  rw [map_one,map_mul,zero_base,zero_mul] at g
  exact one_ne_zero g

theorem separated (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :
    Injective (of (Ideal.span {w V})) := by
  let _ : IsNoetherianRing (Ring V) := noetherian _
  intro x y e
  apply sub_eq_zero.mp
  have v : x-y ∈ ⨅ n : ℕ, (Ideal.span {w V}) ^ n := by
    apply Ideal.mem_iInf.mpr
    intro n
    apply Ideal.pow_le_pow_right (Nat.le_succ _)
    exact Ideal.Quotient.eq.mp (congrArg (level (Ideal.span {w V}) n) e)
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain _ (proper V),Ideal.mem_bot] at v

theorem injective (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :
    Injective (splitAxis V).expansionMap := by
  intro x y h
  apply separated V
  apply (completion V).injective
  rw [preserves,preserves,h]

end Cylinder
end
end ANNS.ChapterIV.JetTopology
