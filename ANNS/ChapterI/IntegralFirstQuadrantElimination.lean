module

public import ANNS.ChapterI.IntegralFirstQuadrantTotal

/-! # Appendix A.1: the general diagonal elimination argument

If the differential of a homogeneous cochain is supported on the bottom
axis, successive column primitives remove all off-axis components. The
correction is an actual total coboundary of the preceding degree. This
single assertion supplies both surjectivity and injectivity of the edge
comparison; no boundedness of the entire double complex is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.Integral.FirstQuadrant.Diagram

variable {C : ℕ → ℕ → Type*} [∀ p q,AddCommGroup (C p q)]
    (K : Diagram C)

def OnAxis (x : Ambient C) : Prop := ∀ p q,x p (q+1)=0
def Before (k : ℕ) (x : Ambient C) : Prop := ∀ p q,p<k → x p q=0

theorem vertical_closed_at {x : Ambient C} {k : ℕ} (hb : Before k x)
    (hD : OnAxis (K.d x)) (q : ℕ) : K.vertical k q (x k q)=0 := by
  have H := hD k q
  rw [K.d_apply,K.v_succ] at H
  have hz : K.h x k (q+1)=0 := by
    cases k with
    | zero => rfl
    | succ k => rw [K.h_succ,hb k (q+1) (by omega),map_zero]
  simpa only [hz,zero_add] using H

theorem eliminate_step {m k q : ℕ} (hkq : k+q+1=m) {x : Ambient C}
    (hx : x ∈ diagonal C m) (hb : Before k x)
    (u : C k q) (hu : K.vertical k q u=x k (q+1)) :
    Before (k+1) (x-K.d (single C k q u)) := by
  intro i j hi
  change x i j-K.d (single C k q u) i j=0
  rw [K.d_single]
  change x i j-(single C (k+1) q (K.horizontal k q u) i j+
    single C k (q+1) (K.vertical k q u) i j)=0
  rw [single_left C (by omega : i ≠ k+1) q j _,zero_add]
  by_cases hik : i=k
  · subst i
    by_cases hj : j=q+1
    · subst j
      rw [single_same,hu,sub_self]
    · rw [single_right C k hj,sub_zero,hx k j (by omega)]
  · rw [single_left C hik,hb i j (by omega),sub_self]

def ColumnsExact : Prop := ∀ p q (x : C p (q+1)),K.vertical p (q+1) x=0 →
  ∃ u : C p q,K.vertical p q u=x

variable (hV : K.ColumnsExact)

include hV in
theorem eliminate_before (m k : ℕ) (hk : k ≤ m) (x : Ambient C)
    (hx : x ∈ diagonal C m) (hD : OnAxis (K.d x)) :
    ∃ t : Ambient C,t ∈ diagonal C ((m : ℤ)-1) ∧ Before k (x-K.d t) := by
  induction k with
  | zero => exact ⟨0,(diagonal C _).zero_mem,fun _ _ h ↦ False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨t,ht,hb⟩ := ih (by omega)
    let y := x-K.d t
    have hdt : K.d t ∈ diagonal C m := by
      have H := K.d_diagonal ht
      simpa only [sub_add_cancel] using H
    have hy : y ∈ diagonal C m := (diagonal C _).sub_mem hx hdt
    have hDy : OnAxis (K.d y) := by
      dsimp [y]
      rw [map_sub,K.d_square,sub_zero]
      exact hD
    let q := m-k-1
    have hkq : k+q+1=m := by dsimp [q]; omega
    obtain ⟨u,hu⟩ := hV k q (y k (q+1)) (K.vertical_closed_at hb hDy (q+1))
    refine ⟨t+single C k q u,?_,?_⟩
    · apply (diagonal C _).add_mem ht
      have H := single_diagonal C k q u
      have he : (k : ℤ)+q=(m : ℤ)-1 := by omega
      rw [he] at H
      exact H
    · have H := K.eliminate_step hkq hy hb u hu
      intro i j hij
      have HH := H i j hij
      change (x-K.d (t+single C k q u)) i j=0
      rw [map_add,← sub_sub]
      exact HH

include hV in
theorem normalize (m : ℕ) (x : Ambient C) (hx : x ∈ diagonal C m)
    (hD : OnAxis (K.d x)) :
    ∃ t : Ambient C,t ∈ diagonal C ((m : ℤ)-1) ∧ OnAxis (x-K.d t) := by
  obtain ⟨t,ht,hb⟩ := K.eliminate_before hV m m le_rfl x hx hD
  refine ⟨t,ht,?_⟩
  have hdt : K.d t ∈ diagonal C m := by
    have H := K.d_diagonal ht
    simpa only [sub_add_cancel] using H
  have hy := (diagonal C _).sub_mem hx hdt
  intro p q
  by_cases hp : p < m
  · exact hb p (q+1) hp
  · exact hy p (q+1) (by omega)

theorem vertical_zero_of_axis {x : Ambient C} (hx : OnAxis x) (hDx : OnAxis (K.d x)) :
    K.v x=0 := by
  funext p q
  change K.v x p q=0
  cases q with
  | zero => rfl
  | succ q =>
    cases q with
    | zero =>
      have H := hDx p 0
      rw [K.d_apply] at H
      have hz : K.h x p 1=0 := by
        cases p with
        | zero => rfl
        | succ p => rw [K.h_succ,hx p 0,map_zero]
      simpa only [hz,zero_add] using H
    | succ q => rw [K.v_succ,hx p q,map_zero]

end ANNS.Integral.FirstQuadrant.Diagram
