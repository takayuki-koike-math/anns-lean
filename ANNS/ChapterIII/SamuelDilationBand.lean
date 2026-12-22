module

public import ANNS.ChapterIII.SamuelDilationApprox

/-! # ANNS III.2.71–72. The image up to the next exceptional power -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
variable {L M N : Submodule B (Multiset ι → B)}
variable {G : σ → Multiset ι → B} {C C₁ : σ → Multiset ι → Prop} {p : σ → Multiset ι}
variable {F : Submodule A (Multiset ι → A)}

open scoped Pointwise

/-- Unshifted columns together with arbitrary shifts multiplied by the
next exceptional power. -/
def band (G : σ → Multiset ι → B) (ε : B) (k : ℕ) :=
  Submodule.span B (range G) ⊔ ε^(k+1) • pool G

theorem pool_column (G : σ → Multiset ι → B) (i : σ) : G i ∈ pool G := by
  simpa only [push_zero] using pool_mem G i 0

theorem band_le (G : σ → Multiset ι → B) (ε : B) (k : ℕ) : band G ε k ≤ pool G := by
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact pool_column G i
  intro g h
  obtain ⟨y,a,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists g _ _).mp h
  exact Submodule.smul_mem _ _ a

theorem dilate_band {F₁ : σ → Multiset ι → A}
    (d₁ : ∀ j, Divided f ε (p j).card (F₁ j) (G j)) :
    ∀ y ∈ shiftSpan F₁ (chosen p k), dilation f ε y ∈ band G ε k := by
  suffices r : shiftSpan F₁ (chosen p k) ≤ (band G ε k).comap (dilation f ε) from
    fun _ h => r h
  apply shift_le
  intro j t h
  rw [Submodule.mem_comap,(d₁ j).shift]
  rcases h with rfl|l
  · rw [push_zero]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self j)))
  apply Submodule.mem_sup_right
  obtain ⟨v,e⟩ := Nat.exists_eq_add_of_le l
  rw [e,pow_add ε k.succ v,mul_smul]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨ε^v • push t (G j),(pool G).smul_mem _ (pool_mem G j t),rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
