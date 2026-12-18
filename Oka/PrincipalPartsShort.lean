module

public import Oka.PrincipalPartsProfile
public import Oka.DiscreteSupportFinite

/-! The length bound for the whole, possibly infinite stalk is detected by one specified jet. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}

open LocalRank DiscreteSupport

def Short (M : SheafOfModules.{0} X.R) (x : X) (n : ℕ) : Prop :=
  FiniteDimensional ℂ (G X.scalars M x) ∧ Module.finrank ℂ (G X.scalars M x) ≤ n

theorem initial_growth (m : M.IsFiniteType) (t : powers X.T X.scalars M x n ≠ ⊥) :
    n ≤ lengthAt X.T X.scalars M x n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have u : powers X.T X.scalars M x n ≠ ⊥ :=
      fun e => t (le_bot_iff.mp ((DiscreteSupport.power_le M x (Nat.le_succ n)).trans e.le))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih u) (DiscreteSupport.length_lt m u))

theorem full (t : powers X.T X.scalars M x n = ⊥) :
    lengthAt X.T X.scalars M x n = Module.finrank ℂ (G X.scalars M x) := by
  have a : Function.Injective (powers X.T X.scalars M x n).mkQ :=
    LinearMap.ker_eq_bot.mp ((Submodule.ker_mkQ _).trans t)
  exact (LinearEquiv.ofBijective _ ⟨a,Submodule.mkQ_surjective _⟩).symm.finrank_eq

theorem short_iff (m : Coherent X.R M) :
    Short M x n ↔ absoluteLength M x n ≤ n := by
  constructor
  · rintro ⟨a,l⟩
    rw [absoluteLength,full (power_zero m.1 a (l.trans (Nat.le_succ n)))]
    exact l
  intro l
  have t : powers X.T X.scalars M x (n+1) = ⊥ := by
    by_contra u
    exact Nat.not_succ_le_self n ((initial_growth m.1 u).trans l)
  exact ⟨(DiscreteSupport.finite_iff m).mpr (zero_dimension m t),
    (full t).ge.trans l⟩

theorem long_analytic (m : Coherent X.R M) (n : ℕ) :
    AnalyticSubset X.A {x | ¬ Short M x n} := by
  have e : {x | ¬ Short M x n} = {x | n+1 ≤ absoluteLength M x n} := by
    ext x
    simp only [mem_ofPred_eq,short_iff m,not_le]
    rfl
  rw [e]
  exact analytic_absolute m _ _
end Oka.Grauert.AnalyticSpace.PrincipalParts
