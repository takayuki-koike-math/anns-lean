module

public import ANNS.ChapterIII.OhsawaFiniteObstruction

/-! # ANNS III.2.196. Countably many simultaneous constraints on two sequences. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4800
open Filter Set Function Topology
variable {U V : Type}

def CountableControl (Q : (ℕ → V) → (ℕ → V) → Prop) : Prop :=
  ∃ B : ℕ → ℕ → Set V, (∀ k x, ∃ m, x ∈ B k m) ∧ ∀ x y, Controlled B x y → Q x y

theorem CountableControl.pull {Q : (ℕ → V) → (ℕ → V) → Prop}
    (h : CountableControl Q) (f : U → V) :
    CountableControl (fun x y => Q (f ∘ x) (f ∘ y)) := by
  obtain ⟨B,c,t⟩ := h
  exact ⟨fun k m => f ⁻¹' B k m,fun k x => c k (f x),fun x y => t (f ∘ x) (f ∘ y)⟩

theorem CountableControl.imp {Q R : (ℕ → V) → (ℕ → V) → Prop}
    (h : CountableControl Q) (step : ∀ x y, Q x y → R x y) : CountableControl R := by
  obtain ⟨B,c,t⟩ := h
  exact ⟨B,c,fun x y d => step x y (t x y d)⟩

theorem control_all {ι : Type} [Countable ι]
    (Q : ι → (ℕ → V) → (ℕ → V) → Prop) (h : ∀ i, CountableControl (Q i)) :
    CountableControl (fun x y => ∀ i, Q i x y) := by
  unfold CountableControl at h
  choose B c t using h
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (ι × ℕ)
  let D (k m : ℕ) : Set V := {v | ∀ z : ι × ℕ, f z = k → v ∈ B z.1 z.2 m}
  refine ⟨D,?_,?_⟩
  · intro k x
    by_cases hn : k ∈ range f
    · obtain ⟨z,rfl⟩ := hn
      obtain ⟨m,b⟩ := c z.1 z.2 x
      exact ⟨m,fun w p => (hf p).symm ▸ b⟩
    · exact ⟨0,fun w p => (hn ⟨w,p⟩).elim⟩
  · intro x y u i
    apply t i
    intro k
    obtain ⟨m,a⟩ := u (f (i,k))
    refine ⟨m,?_⟩
    filter_upwards [a] with n hn using ⟨hn.1 (i,k) rfl,hn.2 (i,k) rfl⟩

end ANNS.ChapterIII.Ohsawa.ClosedRange
