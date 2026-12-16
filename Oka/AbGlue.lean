module

public import Oka.AbSections

/-! Restriction and gluing for abelian sheaves, including directed exhaustions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
variable {X : Type} [TopologicalSpace X]
variable {F G H : AbSheaf X} {U W T Y : Opens X}


theorem rr_eq (F : AbSheaf X) {ι : Type} (U : ι → Opens X) (j : ∀ i, U i ≤ W)
    (h : ∀ x ∈ W, ∃ i, x ∈ U i) (s t : ASec F W)
    (he : ∀ i, rr F (j i) s = rr F (j i) t) : s = t := by
  apply TopCat.Sheaf.eq_of_locally_eq' F U W (fun i => homOfLE (j i)) _ s t he
  intro x hx
  obtain ⟨i,hi⟩ := h x hx
  exact le_iSup U i hi

theorem rr_glue (F : AbSheaf X) {ι : Type} (U : ι → Opens X) (j : ∀ i, U i ≤ W)
    (h : ∀ x ∈ W, ∃ i, x ∈ U i) (s : ∀ i, ASec F (U i))
    (he : ∀ i k (P : Opens X) (a : P ≤ U i) (b : P ≤ U k), rr F a (s i) = rr F b (s k)) :
    ∃ t : ASec F W, ∀ i, rr F (j i) t = s i := by
  have hi : W ≤ iSup U := by
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    exact le_iSup U i hi
  exact (TopCat.Sheaf.existsUnique_gluing' F U W (fun i => homOfLE (j i)) hi s
    (fun i k => he i k _ inf_le_left inf_le_right)).exists

theorem glue_two (F : AbSheaf X) (s : ASec F U) (t : ASec F W)
    (he : rr F (inf_le_left (a := U) (b := W)) s = rr F inf_le_right t) :
    ∃ b : ASec F (U ⊔ W), rr F le_sup_left b = s ∧ rr F le_sup_right b = t := by
  let V : Bool → Opens X := fun i => if i then U else W
  let u : ∀ i, ASec F (V i) := fun i => by cases i; exact t; exact s
  have hi : ∀ i, V i ≤ U ⊔ W := by intro i; cases i; exact le_sup_right; exact le_sup_left
  have hc : ∀ x ∈ U ⊔ W, ∃ i, x ∈ V i := by
    rintro x (hx|hx)
    · exact ⟨true,hx⟩
    · exact ⟨false,hx⟩
  have hm (Y : Opens X) (a : Y ≤ U) (b : Y ≤ W) : rr F a s = rr F b t := by
    have hk := congrArg (rr F (le_inf a b)) he
    rwa [rr_rr,rr_rr] at hk
  obtain ⟨b,hb⟩ := rr_glue F V hi hc u (by
    intro i k Y a b
    cases i <;> cases k
    · rfl
    · exact (hm Y b a).symm
    · exact hm Y a b
    · rfl)
  exact ⟨b,hb true,hb false⟩

theorem eq_two (F : AbSheaf X) (s t : ASec F (U ⊔ W))
    (he : rr F le_sup_left s = rr F le_sup_left t)
    (he' : rr F le_sup_right s = rr F le_sup_right t) : s = t := by
  apply rr_eq F (fun i : Bool => if i then U else W)
    (by intro i; cases i; exact le_sup_right; exact le_sup_left)
  · rintro x (hx|hx)
    · exact ⟨true,hx⟩
    · exact ⟨false,hx⟩
  · intro i
    cases i
    · exact he'
    · exact he

theorem glue_chain (F : AbSheaf X) (L : ℕ → Opens X) (hL : Monotone L)
    (h : ∀ x : X, ∃ n, x ∈ L n) (s : ∀ n, ASec F (L n))
    (he : ∀ n, rr F (hL (Nat.le_succ n)) (s (n+1)) = s n) :
    ∃ t : ASec F ⊤, ∀ n, rr F le_top t = s n := by
  have hh {n m} (a : n ≤ m) : rr F (hL a) (s m) = s n := by
    induction a with
    | refl => exact rr_id F _
    | @step m a ih =>
      rw [← rr_rr F (hL a) (hL (Nat.le_succ m)),he m,ih]
  apply rr_glue F L (fun _ => le_top) (fun x _ => h x) s
  intro i k P a b
  rw [← hh (le_max_left i k),← hh (le_max_right i k),rr_rr,rr_rr]

end Oka.Cartan
