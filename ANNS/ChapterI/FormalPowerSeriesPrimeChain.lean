module

public import ANNS.ChapterI.FormalPowerSeriesDimension
public import ANNS.ChapterI.FormalPowerSeriesFiltration

/-! # The explicit coordinate prime chain in ANNS I.5.18 -/

@[expose] public noncomputable section

namespace ANNS.FormalPowerSeries

variable (K : Type*) [Field K]

/-- Set the first variable to zero. -/
def dropFirst (n : ℕ) : MvPowerSeries (Fin (n + 1)) K →+* MvPowerSeries (Fin n) K :=
  PowerSeries.constantCoeff.comp (MvPowerSeries.finSuccEquiv K n).toRingHom

theorem dropFirst_surjective (n : ℕ) : Function.Surjective (dropFirst K n) := by
  intro p
  exact ⟨(MvPowerSeries.finSuccEquiv K n).symm (PowerSeries.C p), by simp [dropFirst]⟩

@[simp] theorem dropFirst_X_zero (n : ℕ) : dropFirst K n (MvPowerSeries.X 0) = 0 := by
  simp [dropFirst]

@[simp] theorem dropFirst_X_succ (n : ℕ) (i : Fin n) :
    dropFirst K n (MvPowerSeries.X i.succ) = MvPowerSeries.X i := by
  simp [dropFirst]

/-- The first coordinate variable generates the kernel of setting it to zero. -/
theorem dropFirst_kernel (n : ℕ) :
    RingHom.ker (dropFirst K n) = Ideal.span {MvPowerSeries.X (0 : Fin (n + 1))} := by
  rw [dropFirst, ← RingHom.comap_ker, constantCoeff_kernel]
  change (Ideal.span {(PowerSeries.X : PowerSeries (MvPowerSeries (Fin n) K))}).comap
    (MvPowerSeries.finSuccEquiv K n).toRingEquiv = _
  rw [← Ideal.map_symm (MvPowerSeries.finSuccEquiv K n).toRingEquiv, Ideal.map_span,
    Set.image_singleton]
  congr 1
  exact congrArg Set.singleton ((MvPowerSeries.finSuccEquiv K n).symm_apply_eq.mpr
    (MvPowerSeries.finSuccEquiv_X_zero (R := K) (n := n)).symm)

/-- The ideal `(x₀,...,xₖ₋₁)` in `n` formal variables. -/
def coordinateIdeal (n k : ℕ) : Ideal (MvPowerSeries (Fin n) K) :=
  Ideal.span {p | ∃ i : Fin n, i.val < k ∧ p = MvPowerSeries.X i}

@[simp] theorem coordinateIdeal_zero (n : ℕ) : coordinateIdeal K n 0 = ⊥ := by
  simp [coordinateIdeal]

@[simp] theorem coordinateIdeal_no_variables (k : ℕ) : coordinateIdeal K 0 k = ⊥ := by
  simp [coordinateIdeal]

/-- Setting the first variable to zero removes it from the list of generators. -/
theorem coordinateIdeal_map_drop (n k : ℕ) :
    (coordinateIdeal K (n + 1) (k + 1)).map (dropFirst K n) = coordinateIdeal K n k := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, coordinateIdeal, Ideal.span_le]
    rintro p ⟨i, hi, rfl⟩
    change dropFirst K n (MvPowerSeries.X i) ∈ coordinateIdeal K n k
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro _
      simp
    · intro hj
      rw [dropFirst_X_succ]
      exact Ideal.subset_span ⟨j, Nat.lt_of_succ_lt_succ hj, rfl⟩
  · rw [coordinateIdeal, Ideal.span_le]
    rintro p ⟨i, hi, rfl⟩
    rw [← dropFirst_X_succ K n i]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i.succ, by simpa using hi, rfl⟩)

/-- The coordinate ideal is the inverse image of the shorter coordinate ideal. -/
theorem coordinateIdeal_succ (n k : ℕ) :
    coordinateIdeal K (n + 1) (k + 1) = (coordinateIdeal K n k).comap (dropFirst K n) := by
  rw [← coordinateIdeal_map_drop K n k,
    Ideal.comap_map_of_surjective (dropFirst K n) (dropFirst_surjective K n)]
  symm
  apply sup_eq_left.mpr
  change RingHom.ker (dropFirst K n) ≤ _
  rw [dropFirst_kernel, Ideal.span_singleton_le_iff_mem]
  exact Ideal.subset_span ⟨0, Nat.zero_lt_succ k, rfl⟩

/-- Every coordinate ideal in the displayed chain is prime. -/
theorem coordinateIdeal_prime (n k : ℕ) : (coordinateIdeal K n k).IsPrime := by
  induction n generalizing k with
  | zero => simp only [coordinateIdeal_no_variables]; infer_instance
  | succ n ih =>
    cases k with
    | zero => simp only [coordinateIdeal_zero]; infer_instance
    | succ k =>
      rw [coordinateIdeal_succ]
      let := ih k
      infer_instance

/-- A variable is in a coordinate ideal exactly when it is among its generators. -/
theorem X_mem_coordinateIdeal (n k : ℕ) (i : Fin n) :
    MvPowerSeries.X i ∈ coordinateIdeal K n k ↔ i.val < k := by
  induction n generalizing k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases k with
    | zero =>
      simp only [coordinateIdeal_zero, Submodule.mem_bot, Nat.not_lt_zero, iff_false]
      intro h
      have hh := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
      simp [MvPowerSeries.coeff_X] at hh
    | succ k =>
      rw [coordinateIdeal_succ, Ideal.mem_comap]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · rw [dropFirst_X_succ, ih]
        simp

/-- Inclusion along the coordinate chain. -/
theorem coordinateIdeal_mono (n : ℕ) : Monotone (coordinateIdeal K n) := by
  intro k l h
  apply Ideal.span_mono
  rintro p ⟨i, hi, rfl⟩
  exact ⟨i, hi.trans_le h, rfl⟩

/-- Each of the `n` inclusions in the coordinate chain is strict. -/
theorem coordinateIdeal_lt_succ (n k : ℕ) (hk : k < n) :
    coordinateIdeal K n k < coordinateIdeal K n (k + 1) := by
  refine lt_of_le_of_ne (coordinateIdeal_mono K n (Nat.le_succ k)) ?_
  intro h
  have hm : MvPowerSeries.X (⟨k, hk⟩ : Fin n) ∈ coordinateIdeal K n (k + 1) :=
    (X_mem_coordinateIdeal K n (k + 1) ⟨k, hk⟩).mpr (Nat.lt_succ_self k)
  rw [← h, X_mem_coordinateIdeal] at hm
  exact Nat.lt_irrefl k hm

/-- The last coordinate ideal is the ideal of all variables. -/
theorem coordinateIdeal_last (n : ℕ) : coordinateIdeal K n n = variablesIdeal (Fin n) K := by
  unfold coordinateIdeal variablesIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨i, _, rfl⟩
    exact Set.mem_range_self i
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩

/-- The variable ideal is precisely the maximal ideal over a field. -/
theorem variablesIdeal_eq_maximal (σ : Type*) [Finite σ] :
    variablesIdeal σ K = IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
  rw [variablesIdeal_eq_kernel]
  ext p
  simp only [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

end ANNS.FormalPowerSeries

namespace ANNS.ChapterI

/-- I.5.18's explicit coordinate prime chain, with all `n` strict inclusions. -/
theorem example_5_18_prime_chain (n : ℕ) :
    (∀ k, (FormalPowerSeries.coordinateIdeal ℂ n k).IsPrime) ∧
    FormalPowerSeries.coordinateIdeal ℂ n 0 = ⊥ ∧
    (∀ k < n, FormalPowerSeries.coordinateIdeal ℂ n k <
      FormalPowerSeries.coordinateIdeal ℂ n (k + 1)) ∧
    FormalPowerSeries.coordinateIdeal ℂ n n = IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ) := by
  exact ⟨FormalPowerSeries.coordinateIdeal_prime ℂ n,
    FormalPowerSeries.coordinateIdeal_zero ℂ n,
    FormalPowerSeries.coordinateIdeal_lt_succ ℂ n,
    (FormalPowerSeries.coordinateIdeal_last ℂ n).trans
      (FormalPowerSeries.variablesIdeal_eq_maximal ℂ (Fin n))⟩

end ANNS.ChapterI
