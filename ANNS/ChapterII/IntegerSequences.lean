module

public import ANNS.Foundations

/-! # ANNS II.3.33. Countable direct sum and uncountable product -/

@[expose] public section
noncomputable section

open DirectSum

namespace ANNS.ChapterII

theorem example_3_33_ones :
    ¬ ∃ f : ⨁ _ : ℕ, ℤ, ∀ i, f i = 1 := by
  rintro ⟨f,h⟩
  exact Set.infinite_univ ((DFinsupp.finite_support f).subset
    (show Set.univ ⊆ {i | f i ≠ 0} from fun i _ ↦ by simp [h]))

theorem example_3_33_countable : Countable (⨁ _ : ℕ, ℤ) :=
  (finsuppEquivDFinsupp (ι := ℕ) (M := ℤ)).countable_iff.mp inferInstance

theorem example_3_33_uncountable : Uncountable (ℕ → ℤ) := by
  classical
  refine (uncountable_iff_not_countable _).mpr ?_
  intro h
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (ℕ → ℤ)
  let c : Set ℕ → ℕ → ℤ := fun s i ↦ if i ∈ s then 1 else 0
  refine Function.cantor_injective (f ∘ c) (hf.comp ?_)
  intro s t he
  ext i
  have hi := congrFun he i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [c, hs, ht] at hi ⊢

theorem example_3_33_no_equiv : ¬ Nonempty ((⨁ _ : ℕ, ℤ) ≃ (ℕ → ℤ)) := by
  rintro ⟨e⟩
  exact (uncountable_iff_not_countable _).mp example_3_33_uncountable
    (e.countable_iff.mp example_3_33_countable)

theorem example_3_33_no_iso : ¬ Nonempty ((⨁ _ : ℕ, ℤ) ≃+ (ℕ → ℤ)) :=
  fun ⟨e⟩ ↦ example_3_33_no_equiv ⟨e.toEquiv⟩

theorem example_3_33_sets : ¬ Nonempty ((Unit ⊕ Unit) ≃ Unit × Unit) := by
  rintro ⟨e⟩
  exact Sum.inl_ne_inr (e.injective (Subsingleton.elim (e (Sum.inl ())) (e (Sum.inr ()))))

end ANNS.ChapterII
