module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Finset

/-! # III.2.72. Extracting consistent local choices from unrelated finite tests -/

@[expose] public section
open Filter Set
open scoped Classical

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

/-- A finite list of options at each place. Every finite collection of places
has one witness realizing some options there. Select the options once for all
places, keeping finite realizability. The witnesses themselves need not be
finite in number, or carry any transition functions. -/
theorem finite_selection {ι : Type*} {α β : Type*} (options : ι → Set α)
    (realizes : α → β → Prop) (ok : β → Prop)
    (fin : ∀ i, (options i).Finite)
    (test : ∀ J : Finset ι, ∃ b, ok b ∧ ∀ i ∈ J, ∃ a ∈ options i, realizes a b) :
    ∃ f : ι → α, (∀ i, f i ∈ options i) ∧
      ∀ J : Finset ι, ∃ b, ok b ∧ ∀ i ∈ J, realizes (f i) b := by
  choose b hb ht using test
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter (Finset ι))
  have one (i : ι) : ∃ a ∈ options i, ∀ᶠ J in (u : Filter (Finset ι)), realizes a (b J) := by
    apply (Ultrafilter.eventually_exists_mem_iff (f := u)
      (P := fun a J => realizes a (b J)) (fin i)).mp
    exact ((eventually_ge_atTop ({i} : Finset ι)).filter_mono hu).mono fun J h =>
      ht J i (h (Finset.mem_singleton_self i))
  choose f hf he using one
  refine ⟨f,hf,fun J => ?_⟩
  have many : ∀ᶠ K in (u : Filter (Finset ι)), ∀ i ∈ J, realizes (f i) (b K) := by
    induction J using Finset.induction_on with
    | empty => exact Eventually.of_forall (by simp)
    | @insert i J _ ih =>
      filter_upwards [he i,ih] with K hi hK j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact hi
      exact hK j h
  obtain ⟨K,hK⟩ := many.exists
  exact ⟨b K,hb K,hK⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
