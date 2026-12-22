module

public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # ANNS III.2.71–72. Incidence and exponents after a blow-up of a coordinate stratum -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open Set
open scoped Classical
set_option maxRecDepth 5000
abbrev Faces (ι : Type) := Set (Set ι)
variable {ι σ : Type} {E : Faces ι} {u v : ι → ℕ} {i j : ι}

/-- Each new incidence set lies above an old one. The new exceptional
coordinate can occur only over the center. The strict transforms of the
chosen branches never all pass through the same point. -/
def Refines (E : Faces ι) (C : Finset ι) (F : Faces (Option ι)) : Prop :=
  ∀ b ∈ F, ∃ a ∈ E, (∀ i, some i ∈ b → i ∈ a) ∧
    (none ∈ b → (C : Set ι) ⊆ a) ∧ ∃ i ∈ C, some i ∉ b

def raise (C : Finset ι) (u : ι → ℕ) : Option ι → ℕ
  | some k => u k
  | none => ∑ i ∈ C, u i

theorem pair_sum (h : i ≠ j) (u : ι → ℕ) :
    raise {i,j} u none = u i + u j := by simp [raise,h]

def Meet (E : Faces ι) (i j : ι) : Prop := ∃ a ∈ E, i ∈ a ∧ j ∈ a

theorem Meet.symm (h : Meet E i j) : Meet E j i := by
  obtain ⟨a,ha,hi,hj⟩ := h
  exact ⟨a,ha,hj,hi⟩

variable {F : Faces (Option ι)} {k l : ι} {C : Finset ι}

theorem Refines.old (h : Refines E C F) (t : Meet F (some k) (some l)) :
    Meet E k l := by
  obtain ⟨b,hb,hk,hl⟩ := t
  obtain ⟨a,ha,h₁,_⟩ := h b hb
  exact ⟨a,ha,h₁ k hk,h₁ l hl⟩

theorem Refines.exceptional (h : Refines E C F) (t : Meet F none (some k)) (hi : i ∈ C) :
    Meet E i k := by
  obtain ⟨b,hb,he,hk⟩ := t
  obtain ⟨a,ha,h₁,h₂,_⟩ := h b hb
  exact ⟨a,ha,h₂ he hi,h₁ k hk⟩

theorem Refines.separate (h : Refines E {i,j} F) : ¬ Meet F (some i) (some j) := by
  rintro ⟨b,hb,hi,hj⟩
  obtain ⟨_,_,_,_,t,ht,hn⟩ := h b hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact hn hi
  exact hn hj

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
