module

public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.KrullDimension.Regular

/-! # Prime ideals of codimension one, ANNS I.5.19

We write codimension one as `dim(R/I) + 1 = dim R`. This preserves the intended
integer equation even in dimension zero, without truncated subtraction.
-/

@[expose] public noncomputable section

namespace ANNS.Codimension

variable {R : Type*} [CommRing R]

/-- The dimension of a prime quotient is the coheight in the original spectrum. -/
theorem quotient_dimension (p : Ideal R) [p.IsPrime] :
    ringKrullDim (R ⧸ p) = (Order.coheight (⟨p, inferInstance⟩ : PrimeSpectrum R) : WithBot ℕ∞) := by
  let e : PrimeSpectrum (R ⧸ p) ≃o Set.Ici (⟨p, inferInstance⟩ : PrimeSpectrum R) :=
    p.primeSpectrumQuotientOrderIsoZeroLocus
  exact (Order.krullDim_eq_of_orderIso e).trans
    (Order.coheight_eq_krullDim_Ici (⟨p, inferInstance⟩ : PrimeSpectrum R)).symm

/-- Concatenating prime chains below and above a prime gives this dimension bound. -/
theorem height_add_quotient_le (p : Ideal R) [p.IsPrime] :
    (p.height : WithBot ℕ∞) + ringKrullDim (R ⧸ p) ≤ ringKrullDim R := by
  let P : PrimeSpectrum R := ⟨p, inferInstance⟩
  have : Nonempty (PrimeSpectrum R) := ⟨P⟩
  rw [quotient_dimension, ← WithBot.coe_add]
  rw [show p.height = Order.height P from PrimeSpectrum.height_eq_orderHeight P]
  change ((Order.height P + Order.coheight P : ℕ∞) : WithBot ℕ∞) ≤ _
  rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun Q : PrimeSpectrum R => Order.height Q + Order.coheight Q) P)

/-- A regular principal ideal has a quotient of dimension one less. -/
theorem principal_dimension [IsNoetherianRing R] [IsLocalRing R]
    {f : R} (hreg : f ∈ nonZeroDivisors R) (hm : f ∈ IsLocalRing.maximalIdeal R) :
    ringKrullDim (R ⧸ Ideal.span {f}) + 1 = ringKrullDim R :=
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hreg hm

/-- In a Noetherian local domain, codimension one forces height one. -/
theorem height_eq_one_of_codimension [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    (p : Ideal R) [p.IsPrime]
    (h : ringKrullDim (R ⧸ p) + 1 = ringKrullDim R) : p.height = 1 := by
  let P : PrimeSpectrum R := ⟨p, inferInstance⟩
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := p))
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (Order.coheight_lt_top P).ne
  have hd : ringKrullDim (R ⧸ p) = ((b : ℕ∞) : WithBot ℕ∞) :=
    (quotient_dimension p).trans (congrArg (fun t : ℕ∞ => (t : WithBot ℕ∞)) hb.symm)
  have hh := height_add_quotient_le p
  rw [← ha, ← h, hd] at hh
  have hab : a + b ≤ b + 1 := by exact_mod_cast hh
  have hp : p ≠ ⊥ := by
    intro hp
    have he : ringKrullDim (R ⧸ p) = ringKrullDim R := by
      rw [hp]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)
    rw [← he, hd] at h
    have hb' : b + 1 = b := by exact_mod_cast h
    omega
  have ha0 : a ≠ 0 := by
    intro ha0
    apply hp
    apply Ideal.height_eq_zero_iff_eq_bot.mp
    rw [← ha, ha0]
    rfl
  have ha1 : a = 1 := by omega
  rw [← ha, ha1]
  rfl

/-- The UFD converse, with an actual non-zero-divisor generator. -/
theorem principal_of_codimension [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (p : Ideal R) [p.IsPrime]
    (h : ringKrullDim (R ⧸ p) + 1 = ringKrullDim R) :
    ∃ f ∈ IsLocalRing.maximalIdeal R, f ∈ nonZeroDivisors R ∧ p = Ideal.span {f} := by
  have hh := height_eq_one_of_codimension p h
  have hp := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hh
  obtain ⟨f, hf⟩ := hp
  have hf0 : f ≠ 0 := by
    intro hz
    apply p.ne_bot_of_height_eq_one hh
    simpa [hz] using hf
  refine ⟨f, ?_, mem_nonZeroDivisors_iff_ne_zero.mpr hf0, hf⟩
  apply IsLocalRing.le_maximalIdeal (J := p) Ideal.IsPrime.ne_top'
  rw [hf]
  exact Ideal.subset_span (Set.mem_singleton f)

end ANNS.Codimension

namespace ANNS.ChapterI

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- I.5.19, forward implication. The residue field need not be `ℂ`. -/
theorem theorem_5_19_forward (p : Ideal R)
    (h : ∃ f ∈ IsLocalRing.maximalIdeal R, f ∈ nonZeroDivisors R ∧ p = Ideal.span {f}) :
    ringKrullDim (R ⧸ p) + 1 = ringKrullDim R := by
  obtain ⟨f, hm, hr, rfl⟩ := h
  exact Codimension.principal_dimension hr hm

/-- I.5.19, the equivalence for a UFD. Codimension one is expressed additively. -/
theorem theorem_5_19 [IsDomain R] [UniqueFactorizationMonoid R] (p : Ideal R) [p.IsPrime] :
    (∃ f ∈ IsLocalRing.maximalIdeal R, f ∈ nonZeroDivisors R ∧ p = Ideal.span {f}) ↔
      ringKrullDim (R ⧸ p) + 1 = ringKrullDim R :=
  ⟨theorem_5_19_forward p, Codimension.principal_of_codimension p⟩

end ANNS.ChapterI
