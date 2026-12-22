module

public import ANNSUedaBridge.FormalTensorFree

/-! # ANNS IV.2.19. Lifting successive corrections in a finitely generated span -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Completed.Division
open Tower ModuleTower
variable {A : Type} [CommRing A] {I : Ideal A} {m n : ℕ}
    {M N P : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P]

variable {I₀ K T : Type} [Fintype I₀] [Fintype K] [Fintype T]

/-- Build the scalar inverse limit directly from congruences between
successive coefficients. -/
theorem coefficients (I : Ideal A) (u : ℕ → A)
    (e : ∀ n, u (n+1) - u n ∈ I ^ (n+1)) :
    ∃ a : Tower.Limit I, ∀ n, Tower.level I n a = Tower.take I n (u n) := by
  have d (m n : ℕ) (h : m ≤ n) : Tower.take I m (u n) = Tower.take I m (u m) := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      exact Eq.trans (Ideal.Quotient.eq.mpr
        (Ideal.pow_le_pow_right (Nat.succ_le_succ hn) (e n))) ih
  exact ⟨⟨fun n => Tower.take I n (u n),fun n m h => d m n h⟩,fun _ => rfl⟩

/-- Keeping the tuple fixed, express a Cauchy sequence by coefficients
whose own successive differences have the specified orders. -/
theorem lift_span (I : Ideal A) (s : K → M) (z : ℕ → M)
    (e : z 0 ∈ Submodule.span A (Set.range s))
    (d : ∀ n, z (n+1) - z n ∈ I ^ (n+1) • Submodule.span A (Set.range s)) :
    ∃ (b : K → Tower.Limit I) (c : ℕ → K → A),
      (∀ n k, Tower.level I n (b k) = Tower.take I n (c n k)) ∧
      ∀ n, linMap s (c n) = z n := by
  obtain ⟨a,t⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp e
  choose f g h using fun n => (span_part s _).mp (d n)
  let c : ℕ → K → A := Nat.rec a (fun n w => f n + w)
  have k (i : K) (n : ℕ) : c (n+1) i - c n i ∈ I ^ (n+1) := by
    change f n i + c n i - c n i ∈ _
    rw [add_sub_cancel_right]
    exact g n i
  choose b v using fun i => coefficients I (fun n => c n i) (k i)
  refine ⟨b,c,fun n i => v i n,?_⟩
  intro n
  induction n with
  | zero => exact t
  | succ n ih =>
    change linMap s (f n + c n) = _
    rw [map_add,h,ih,sub_add_cancel]


end FormalPrinciple.Change.FormalSpace.Completed.Division
end
end ANNS.ChapterIV.JetTopology
