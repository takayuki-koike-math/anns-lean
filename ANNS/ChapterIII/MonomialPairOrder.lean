module

public import ANNS.ChapterIII.MonomialPairFaces
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # ANNS III.2.71–72. Local divisibility and crossings of exponent vectors -/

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
variable {ι σ : Type} {E : Faces ι} {u v : ι → ℕ} {i j : ι}
variable {F : Faces (Option ι)} {C : Finset ι} {k l : ι} {N : ℕ}

def LeOn (u v : ι → ℕ) (a : Set ι) : Prop := ∀ i ∈ a, u i ≤ v i

theorem LeOn.refl (u : ι → ℕ) (a : Set ι) : LeOn u u a := fun _ _ => le_rfl

theorem LeOn.trans {w : ι → ℕ} {a : Set ι} (h : LeOn u v a) (g : LeOn v w a) :
    LeOn u w a := fun t ht => (h t ht).trans (g t ht)

def Ordered (E : Faces ι) (u v : ι → ℕ) : Prop :=
  ∀ a ∈ E, LeOn u v a ∨ LeOn v u a

def Cross (E : Faces ι) (u v : ι → ℕ) (i j : ι) : Prop :=
  Meet E i j ∧ v i < u i ∧ u j < v j

theorem Cross.ne (h : Cross E u v i j) : i ≠ j := fun e => by
  subst j
  exact (not_lt_of_ge h.2.2.le) h.2.1

theorem ordered_iff :
    Ordered E u v ↔ ∀ i j, ¬ Cross E u v i j := by
  constructor
  · rintro h i j ⟨⟨a,ha,hi,hj⟩,hu,hv⟩
    exact (h a ha).elim (fun e => (not_lt_of_ge (e i hi)) hu)
      (fun e => (not_lt_of_ge (e j hj)) hv)
  intro h a ha
  by_cases e : LeOn u v a
  · exact Or.inl e
  right
  unfold LeOn at e
  push Not at e
  obtain ⟨i,hi,hu⟩ := e
  intro j hj
  exact le_of_not_gt fun hv => h i j ⟨⟨a,ha,hi,hj⟩,hu,hv⟩

theorem LeOn.raise {a : Set ι} {b : Set (Option ι)} (h : LeOn u v a)
    (h₁ : ∀ i, some i ∈ b → i ∈ a) (h₂ : none ∈ b → (C : Set ι) ⊆ a) :
    LeOn (Monomial.raise C u) (Monomial.raise C v) b := by
  rintro (_|t) ht
  · exact Finset.sum_le_sum fun i hi => h i (h₂ ht hi)
  exact h _ (h₁ _ ht)

theorem Ordered.raise (h : Ordered E u v) (t : Refines E C F) :
    Ordered F (Monomial.raise C u) (Monomial.raise C v) := by
  intro b hb
  obtain ⟨a,ha,ho,he,_⟩ := t b hb
  exact (h a ha).imp (fun g => g.raise ho he) (fun g => g.raise ho he)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
