module

public import ANNS.ChapterIII.SamuelPivotResidue

/-! # ANNS III.2.71–72. Spans of specified monomial multiples -/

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

/-- Span of a specified collection of monomial multiples of columns. -/
def shiftSpan (G : σ → Multiset ι → B) (C : σ → Multiset ι → Prop) :=
  Submodule.span B {g | ∃ i t, C i t ∧ push t (G i) = g}

theorem shift_mem (G : σ → Multiset ι → B) (i : σ) (t : Multiset ι) (h : C i t) :
    push t (G i) ∈ shiftSpan G C :=
  Submodule.subset_span ⟨i,t,h,rfl⟩

theorem shift_le (h : ∀ i t, C i t → push t (G i) ∈ M) : shiftSpan G C ≤ M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,t,e,rfl⟩
  exact h i t e

theorem shift_push (e : g ∈ shiftSpan G C) (s : Multiset ι)
    (h : ∀ i t, C i t → C₁ i (t+s)) : push s g ∈ shiftSpan G C₁ := by
  suffices a : shiftSpan G C ≤ (shiftSpan G C₁).comap (push s) from a e
  apply shift_le
  intro i t b
  rw [Submodule.mem_comap,← push_right]
  exact shift_mem G i _ (h _ _ b)

theorem shift_mono (G : σ → Multiset ι → B) (h : ∀ i t, C i t → C₁ i t) :
    shiftSpan G C ≤ shiftSpan G C₁ :=
  shift_le fun i t e => shift_mem _ _ _ (h i t e)

def pool (G : σ → Multiset ι → B) := shiftSpan G (fun _ _ => True)

theorem pool_mem (G : σ → Multiset ι → B) (i : σ) (t : Multiset ι) :
    push t (G i) ∈ pool G := shift_mem _ _ _ trivial

theorem pool_push (h : g ∈ pool G) (t : Multiset ι) :
    push t g ∈ pool G := shift_push h t fun _ _ _ => trivial

def chosen (p : σ → Multiset ι) (k : ℕ) (i : σ) (t : Multiset ι) : Prop :=
  t = 0 ∨ k < (p i).card + t.card

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
