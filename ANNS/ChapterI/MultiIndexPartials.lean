module

public import ANNS.ChapterI.SmoothSchwarz

/-! # ANNS canonical multiindices

A multiindex is literally a tuple of natural numbers with prescribed total
degree. Its canonical word lists coordinate 0 first, then coordinate 1, etc.
Schwarz symmetry identifies it with every ordered word of those multiplicities.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.SmoothPartials

/-- The ordinary n-tuple of nonnegative integers of total degree m. -/
abbrev MultiIndex (n m : ℕ) := {α : Fin n → ℕ // ∑ i, α i = m}

instance (n m : ℕ) : Fintype (MultiIndex n m) :=
  Fintype.ofEquiv (Sym (Fin n) m) (Sym.equivNatSumOfFintype (Fin n) m)

/-- The multiset with multiplicity αᵢ of coordinate i. -/
def coordinateMultiset {n m : ℕ} (α : MultiIndex n m) : Multiset (Fin n) :=
  ((Sym.equivNatSumOfFintype (Fin n) m).symm α : Multiset (Fin n))

theorem coordinateMultiset_card {n m : ℕ} (α : MultiIndex n m) :
    (coordinateMultiset α).card = m := ((Sym.equivNatSumOfFintype (Fin n) m).symm α).property

theorem coordinateMultiset_count {n m : ℕ} (α : MultiIndex n m) (i : Fin n) :
    (coordinateMultiset α).count i = α.val i := by
  have h := congrArg (fun a : MultiIndex n m ↦ a.val i)
    ((Sym.equivNatSumOfFintype (Fin n) m).apply_symm_apply α)
  exact h

def canonicalWord {n m : ℕ} (α : MultiIndex n m) : List (Fin n) :=
  (coordinateMultiset α).sort (· ≤ ·)

theorem canonicalWord_length {n m : ℕ} (α : MultiIndex n m) :
    (canonicalWord α).length = m := by
  simpa [canonicalWord] using coordinateMultiset_card α

theorem canonicalWord_count {n m : ℕ} (α : MultiIndex n m) (i : Fin n) :
    (canonicalWord α).count i = α.val i := by
  rw [← Multiset.coe_count, canonicalWord, Multiset.sort_eq]
  exact coordinateMultiset_count α i

/-- The sorted tuple of coordinate directions, with the source derivative order. -/
def canonicalDirections {n m : ℕ} (α : MultiIndex n m) : Fin m → Fin n :=
  fun i ↦ (canonicalWord α).get ⟨i.val, by simpa only [canonicalWord_length] using i.isLt⟩

theorem ofFn_canonicalDirections {n m : ℕ} (α : MultiIndex n m) :
    List.ofFn (canonicalDirections α) = canonicalWord α := by
  apply List.ext_getElem
  · simp [canonicalWord_length]
  · intro i hi hj
    simp [canonicalDirections]

theorem canonicalWord_sorted {n m : ℕ} (α : MultiIndex n m) :
    (canonicalWord α).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _

/-- Count the occurrences of each coordinate in an ordered word. -/
def wordIndex {n m : ℕ} (v : Fin m → Fin n) : MultiIndex n m :=
  Sym.equivNatSumOfFintype (Fin n) m ⟨↑(List.ofFn v), by simp⟩

theorem wordIndex_apply {n m : ℕ} (v : Fin m → Fin n) (i : Fin n) :
    (wordIndex v).val i = (List.ofFn v).count i := by
  simp [wordIndex, Multiset.coe_count]

theorem canonicalWord_perm {n m : ℕ} (v : Fin m → Fin n) :
    (canonicalWord (wordIndex v)).Perm (List.ofFn v) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [canonicalWord_count, wordIndex_apply]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ}

/-- The standard grouped coordinate coordinatePartial derivative, in increasing coordinate order. -/
def coordinatePartial (b : Fin n → E) (α : MultiIndex n m) (f : E → F) : E → F :=
  word ((canonicalWord α).map b) f

theorem partial_eq_iteratedFDeriv (b : Fin n → E) {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (α : MultiIndex n m) {x : E} (hx : x ∈ U) :
    coordinatePartial b α f x = iteratedFDeriv ℝ m f x (b ∘ canonicalDirections α) := by
  have hw : List.ofFn (b ∘ canonicalDirections α) = (canonicalWord α).map b := by
    rw [← List.map_ofFn, ofFn_canonicalDirections]
  have hh := word_ofFn hU hf m (b ∘ canonicalDirections α) hx
  rw [hw] at hh
  exact hh

theorem iteratedFDeriv_eq_partial (b : Fin n → E) {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (v : Fin m → Fin n) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ m f x (b ∘ v) = coordinatePartial b (wordIndex v) f x := by
  have hw : List.ofFn (b ∘ v) = (List.ofFn v).map b := by rw [← List.map_ofFn]
  have hp := word_perm hU hf ((canonicalWord_perm v).map b) hx
  have hh := word_ofFn hU hf m (b ∘ v) hx
  rw [hw] at hh
  exact hh.symm.trans hp.symm

end ANNS.SmoothPartials
