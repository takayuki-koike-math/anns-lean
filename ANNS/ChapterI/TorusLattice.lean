module

public import ANNS.ChapterI.TorusCovering

/-! # Integer translations and the torus quotient, ANNS I.7.7 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.AlgebraicTopology

/-- Equality under the normalized exponential means an integer difference. -/
theorem circleCover_eq_iff (x y : ℝ) : circleCover x = circleCover y ↔
    ∃ m : ℤ, x = y + (m : ℝ) := by
  unfold circleCover
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    calc
      2 * Real.pi * x = 2 * Real.pi * y + (m : ℝ) * (2 * Real.pi) := hm
      _ = 2 * Real.pi * (y + (m : ℝ)) := by ring
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

/-- The fibers are precisely the integer-lattice orbits. -/
theorem torusCover_eq_iff (n : ℕ) (x y : Fin n → ℝ) : torusCover n x = torusCover n y ↔
    ∃ m : Fin n → ℤ, x = y + fun i ↦ (m i : ℝ) := by
  constructor
  · intro h
    have hi (i : Fin n) : ∃ m : ℤ, x i = y i + (m : ℝ) :=
      (circleCover_eq_iff _ _).mp (congrFun h i)
    choose m hm using hi
    exact ⟨m, funext hm⟩
  · rintro ⟨m, rfl⟩
    funext i
    exact (circleCover_eq_iff _ _).mpr ⟨m i, rfl⟩

/-- Integer translation as an actual homeomorphism of real n-space. -/
def integerTranslation {n : ℕ} (m : Fin n → ℤ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  Homeomorph.addRight (fun i ↦ (m i : ℝ))

theorem integerTranslation_preserves {n : ℕ} (m : Fin n → ℤ) :
    torusCover n ∘ integerTranslation m = torusCover n := by
  funext x
  exact (torusCover_eq_iff n _ _).mpr ⟨m, rfl⟩

/-- Composition of the deck translations is addition in Z^n. -/
theorem integerTranslation_add {n : ℕ} (m k : Fin n → ℤ) (x : Fin n → ℝ) :
    integerTranslation (m + k) x = integerTranslation m (integerTranslation k x) := by
  funext i
  change x i + ((m i + k i : ℤ) : ℝ) = (x i + (k i : ℝ)) + (m i : ℝ)
  push_cast
  ring

/-- Every deck transformation is exactly one integer translation. -/
theorem deckTransformation_eq_translation (n : ℕ)
    (φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (hφ : torusCover n ∘ φ = torusCover n) :
    ∃! m : Fin n → ℤ, (φ : (Fin n → ℝ) → (Fin n → ℝ)) = integerTranslation m := by
  obtain ⟨m, hm⟩ := (torusCover_eq_iff n (φ 0) 0).mp (congrFun hφ 0)
  have he : (φ : (Fin n → ℝ) → (Fin n → ℝ)) = integerTranslation m := by
    apply (torusCover_covering n).eq_of_comp_eq φ.continuous (integerTranslation m).continuous
      (hφ.trans (integerTranslation_preserves m).symm) 0
    exact hm
  refine ⟨m, he, ?_⟩
  intro k hk
  have h0 := congrFun (hk.symm.trans he) 0
  funext i
  have hi := congrFun h0 i
  change (0 : ℝ) + (k i : ℝ) = 0 + (m i : ℝ) at hi
  simp only [zero_add] at hi
  exact_mod_cast hi

/-- The continuous real-to-torus map. -/
def torusContinuousCover (n : ℕ) : C(Fin n → ℝ, Torus n) :=
  ⟨torusCover n, (torusCover_covering n).continuous⟩

/-- The actual quotient topology by integer-lattice orbits, characterized by `torusCover_eq_iff`. -/
abbrev LatticeQuotient (n : ℕ) := Quotient (Setoid.ker (torusContinuousCover n))

/-- I.7.7: real n-space modulo its integer lattice is homeomorphic to the torus. -/
def latticeQuotientHomeomorph (n : ℕ) : LatticeQuotient n ≃ₜ Torus n :=
  ((torusCover_covering n).isLocalHomeomorph.isOpenMap.isQuotientMap
    (torusContinuousCover n).continuous (torusCover_surjective n)).homeomorph

/-- The half-open unit cube used as a fundamental domain in ANNS. -/
def unitFundamentalDomain (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

/-- Every lattice orbit has exactly one representative in [0,1)^n. -/
theorem fundamentalDomain_unique (n : ℕ) (x : Fin n → ℝ) :
    ∃! y : Fin n → ℝ, y ∈ unitFundamentalDomain n ∧ torusCover n y = torusCover n x := by
  let y : Fin n → ℝ := fun i ↦ Int.fract (x i)
  have hy : y ∈ unitFundamentalDomain n := fun i ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hcov : torusCover n y = torusCover n x := by
    funext i
    apply (circleCover_eq_iff _ _).mpr
    exact ⟨-⌊x i⌋, by simp [y, Int.fract, sub_eq_add_neg]⟩
  refine ⟨y, ⟨hy, hcov⟩, ?_⟩
  rintro z ⟨hz, hzx⟩
  funext i
  obtain ⟨m, hm⟩ := (circleCover_eq_iff (z i) (y i)).mp (congrFun (hzx.trans hcov.symm) i)
  have hmin : (-1 : ℝ) < (m : ℝ) := by linarith [(hz i).1, (hy i).2]
  have hmax : (m : ℝ) < 1 := by linarith [(hz i).2, (hy i).1]
  have hmi : (-1 : ℤ) < m := by exact_mod_cast hmin
  have hma : m < (1 : ℤ) := by exact_mod_cast hmax
  have hm0 : m = 0 := by omega
  simpa [hm0] using hm

end ANNS.AlgebraicTopology
