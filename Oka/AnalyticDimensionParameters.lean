module

public import Oka.AnalyticDimensionHyperplane

/-! Systems of parameters selected among global functions on a Stein space characterize the local dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {d n : ℕ}

open scoped ENat

def Parameters (A : Functions X) (E : Set X) (p : X) (s : Fin n → A.Global) : Prop :=
  ∀ᶠ z in 𝓝 p, z ∈ E → A.tuple s z = A.tuple s p → z = p

theorem parameters (a : Atlas A) (H : IsStein A) (h : AnalyticSubset A E)
    (b : localDim A E p ≤ n) : ∃ s : Fin n → A.Global, Parameters A E p s := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero] at b
    refine ⟨Fin.elim0,?_⟩
    filter_upwards [(isolated_iff a h p).mpr b] with z hz
    exact fun k _ => hz k
  | succ n ih =>
    obtain ⟨s,g⟩ := simultaneous a H h
    obtain ⟨t,u⟩ := ih (AnalyticSets.inter h (level a s _)) (g p n b)
    refine ⟨Fin.cons s t,?_⟩
    unfold Parameters at u
    filter_upwards [u] with z hz
    intro k e
    refine hz ⟨k,?_⟩ ?_
    · simpa [Functions.tuple] using congrFun e 0
    · ext i
      simpa [Functions.tuple] using congrFun e i.succ

theorem Parameters.bound (a : Atlas A) (h : AnalyticSubset A E) (hp : p ∈ E)
    {s : Fin n → A.Global} (u : Parameters A E p s) : localDim A E p ≤ n := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,← isolated_iff a h p]
    unfold Parameters at u
    filter_upwards [u] with z hz
    exact fun k => hz k (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have b : Parameters A (E ∩ {x | A.val (s 0) x = A.val (s 0) p}) p (fun i : Fin n => s i.succ) := by
      unfold Parameters at u
      filter_upwards [u] with z hz
      rintro ⟨k,r⟩ e
      exact hz k (funext (Fin.cases r (fun i => congrFun e i)))
    rw [Nat.cast_succ]
    exact (level_lower a h (s 0) hp).trans
      (add_le_add_left (ih (AnalyticSets.inter h (level a _ _)) ⟨hp,rfl⟩ b) _)

theorem parameters_iff (a : Atlas A) (H : IsStein A) (h : AnalyticSubset A E)
    (hp : p ∈ E) (n : ℕ) :
    localDim A E p ≤ n ↔ ∃ s : Fin n → A.Global, Parameters A E p s :=
  ⟨parameters a H h,fun ⟨_,u⟩ => u.bound a h hp⟩
end Oka.Grauert.AnalyticDimension
