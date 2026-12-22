module

public import ANNS.ChapterIII.SteinPotentialStep

/-! # ANNS III.2.157. Stabilization on compact sets and exhaustion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1620000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Space
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert Oka.Transfer
open Strict ANNS.RegularizedMax
variable {X I J : Type} [TopologicalSpace X] {A : Functions X}
variable {x : X} {v w : X → ℝ} {K L : Set X}
variable [Fintype I] [Fintype J] {s : I → A.Global}
variable {E : ShellTower A} {n : ℕ}

/-- Repeated regularized maxima. Each v n has genuine strict extensions
    at points of the next compact set, irrespective of the ambient dimensions
    used at previous stages. -/
structure IncreasingPotentials (E : ShellTower A) (v : ℕ → X → ℝ) : Prop where
  strict : ∀ n, ∀ x ∈ E.C (n+1), PositiveAt A (v n) x
  mono : Monotone v
  same : ∀ n, EqOn (v (n+1)) (v n) (E.C n)
  growth : ∀ n, ∀ x ∈ E.shell n, n < v (n+1) x

theorem potential_sequence (M : Kernel 1) (a : IsStein A) (E : ShellTower A) :
    ∃ v : ℕ → X → ℝ, IncreasingPotentials E v := by
  let B (n : ℕ) := {v : X → ℝ // Continuous v ∧ ∀ x ∈ E.C (n+1), PositiveAt A v x}
  have r : Ready (E.P 0).s (E.C (0+1)) := by rw [← E.outside]; exact (E.P 0).ready
  let b : B 0 := ⟨_,tupleNorm_continuous (E.P 0).s,fun _ h => tupleNorm_positive a r h⟩
  have t (n) (u : B n) : ∃ w : B (n+1), u.val ≤ w.val ∧ EqOn w.val u.val (E.C n) ∧
      ∀ x ∈ E.shell n, n < w.val x := by
    obtain ⟨f,k,g,l,j,p⟩ := potential_step M a E n u.property.1 u.property.2
    exact ⟨⟨f,k,g⟩,l,j,p⟩
  choose step up eq grow using t
  let v : ∀ n, B n := Nat.rec (motive := B) b step
  exact ⟨fun n => (v n).val,fun n => (v n).property.2,
    monotone_nat_of_le_succ (fun n => up n (v n)),fun n => eq n (v n),
    fun n => grow n (v n)⟩

variable {u : ℕ → X → ℝ}

theorem IncreasingPotentials.stabilizes (a : IncreasingPotentials E u) {m : ℕ} (i : n ≤ m) :
    EqOn (u m) (u n) (E.C n) := by
  intro y hy
  induction m, i using Nat.le_induction with
  | base => rfl
  | succ m h r => exact (a.same m (E.monoC h hy)).trans r

/-- Pointwise choice of a sufficiently large index. Agreement on overlaps
    makes this choice immaterial. -/
theorem IncreasingPotentials.limit (a : IncreasingPotentials E u) :
    ∃ v : X → ℝ, (∀ x, PositiveAt A v x) ∧ ∀ n, u n ≤ v := by
  have h (x : X) : ∃ n, x ∈ interior (E.C n) := by
    obtain ⟨n,hx⟩ := E.cover x
    exact ⟨n+1,by rw [← E.outside]; exact hx.1⟩
  choose k t using h
  let v (x) := u (k x) x
  have g (n : ℕ) : EqOn (u n) v (E.C n) := by
    intro x hx
    exact (a.stabilizes (le_max_left n (k x)) hx).symm.trans
      (a.stabilizes (le_max_right n (k x)) (interior_subset (t x)))
  refine ⟨v,fun x => ?_,fun n x => ?_⟩
  · have l := E.step _ (interior_subset (t x))
    exact (a.strict (k x) x l).congr
      (Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (t x)) (fun _ hy => g _ hy))
  · have i := le_max_right n (k x)
    exact (a.mono (le_max_left n (k x)) x).trans_eq (g _ (E.monoC i (interior_subset (t x))))

theorem IncreasingPotentials.exhausts [T2Space X] (a : IncreasingPotentials E u)
    (p : ∀ x, PositiveAt A v x) (l : ∀ n, u n ≤ v) : Exhausts v := by
  apply exhausts_of_le
  intro c
  obtain ⟨n,hn⟩ := exists_nat_gt c
  apply (E.compact (n+1)).of_isClosed_subset (isClosed_le (continuous p) continuous_const)
  intro x hx
  by_contra w
  obtain ⟨m,i,j⟩ := E.exists_shell n x w
  have e : (n : ℝ) ≤ m := by exact_mod_cast i
  exact (not_lt_of_ge (show v x ≤ c from hx)) ((hn.trans_le e).trans
    ((a.growth m x j).trans_le (l (m+1) x)))

theorem stein_exhaustion [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (a : IsStein A) : ∃ v : X → ℝ, Exhausts v ∧ ∀ x, PositiveAt A v x := by
  cases isEmpty_or_nonempty X with
  | inl e =>
    exact ⟨fun _ => 0,fun _ => (Set.toFinite _).isCompact,fun x => isEmptyElim x⟩
  | inr e =>
    obtain ⟨E⟩ := a.shellTower
    obtain ⟨u,b⟩ := potential_sequence (standardProfile.toKernel (by norm_num)) a E
    obtain ⟨v,p,l⟩ := b.limit
    exact ⟨v,b.exhausts p l,p⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

