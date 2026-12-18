module

public import Oka.DepthDetection

/-! A prime test for a strict upper bound on the dimension of an ideal quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup L] [Module R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}

theorem finite_prime [a : p.IsPrime] (h : ringKrullDim R ≤ n) :
    ∃ d : ℕ, ringKrullDim (R ⧸ p) = d ∧ d ≤ n := by
  have k := (ringKrullDim_quotient_le p).trans h
  rw [← codimension,← WithBot.coe_natCast,WithBot.coe_le_coe] at k
  obtain ⟨d,t⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (k.trans_lt (ENat.natCast_lt_top n)))
  rw [← t,Nat.cast_le] at k
  exact ⟨d,by rw [← codimension,← WithBot.coe_natCast,t],k⟩

theorem quotient_upper (I : Ideal R) {r : WithBot ℕ∞}
    (h : ∀ p : Ideal R, p.IsPrime → I ≤ p → ringKrullDim (R ⧸ p) ≤ r) :
    ringKrullDim (R ⧸ I) ≤ r := by
  rw [ringKrullDim_quotient,Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro p
  refine le_trans ?_ (h p.val.asIdeal p.val.isPrime p.property)
  rw [Order.coheight_eq_krullDim_Ici,ringKrullDim_quotient]
  let j : Set.Ici p → PrimeSpectrum.zeroLocus (p.val.asIdeal : Set R) :=
    fun q => ⟨q.val.val,show p.val.asIdeal ≤ q.val.val.asIdeal from q.property⟩
  exact Order.krullDim_le_of_strictMono j (fun _ _ t => t)

theorem small_of_primes (I : Ideal R) (h : ringKrullDim R ≤ n)
    (t : ∀ (p : Ideal R) [p.IsPrime] (d : ℕ), ringKrullDim (R ⧸ p) = d →
      k ≤ d → d ≤ n → ¬ I ≤ p) :
    ringKrullDim (R ⧸ I) < k := by
  cases k with
  | zero =>
    have a : ringKrullDim (R ⧸ I) ≤ ⊥ := by
      apply quotient_upper
      intro p _ i
      obtain ⟨d,b,u⟩ := finite_prime (p := p) h
      exact (t p d b (Nat.zero_le _) u i).elim
    exact a.trans_lt (by rw [← WithBot.coe_natCast]; exact WithBot.bot_lt_coe _)
  | succ k =>
    have a : ringKrullDim (R ⧸ I) ≤ k := by
      apply quotient_upper
      intro p _ i
      obtain ⟨d,b,u⟩ := finite_prime (p := p) h
      rw [b,Nat.cast_le]
      exact Nat.le_of_not_gt (fun j => t p d b j u i)
    exact a.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self k))
end Oka.Grauert.Depth
