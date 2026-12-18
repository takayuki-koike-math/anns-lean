module

public import Oka.DepthAssociated

/-! Dimension of every associated prime bounds the length of regular sequences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
variable [AddCommGroup N] [Module R N] [Module.Finite R N]
variable [AddCommGroup V] [Module R V] [Module.Finite R V]
variable [AddCommGroup L] [Module R L] [Module.Finite R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem codimension (p : Ideal R) [t : p.IsPrime] :
    ((Order.coheight (⟨p,t⟩ : PrimeSpectrum R)) : WithBot ℕ∞) = ringKrullDim (R ⧸ p) := by
  rw [Order.coheight_eq_krullDim_Ici,ringKrullDim_quotient]
  rfl

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem prime_lt [p.IsPrime] [q.IsPrime] (h : p < q) :
    ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p) := by
  rw [← codimension,← codimension,← WithBot.coe_one,← WithBot.coe_add,WithBot.coe_le_coe]
  exact Order.coheight_add_one_le h

theorem length_le (a : IsAssociatedPrime p M) (t : IsWeaklyRegular M l)
    (h : ∀ x ∈ l, x ∈ maximalIdeal R) : (l.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction l generalizing M p with
  | nil =>
    let _ := a.isPrime
    rw [List.length_nil,Nat.cast_zero,← codimension]
    exact WithBot.coe_le_coe.mpr bot_le
  | cons x l ih =>
    obtain ⟨u,t⟩ := (isWeaklyRegular_cons_iff M x l).mp t
    obtain ⟨q,b,j⟩ := cut_prime a (h _ List.mem_cons_self) u
    let _ := a.isPrime
    let _ := b.isPrime
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left (ih b t (fun z m => h z (List.mem_cons_of_mem x m))) 1).trans
      (prime_lt j)
end Oka.Grauert.Depth
