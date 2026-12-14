module

public import ANNS.ChapterI.IntegralFirstQuadrantElimination
public import ANNS.ChapterI.IntegralGradedSubcomplex

/-! # Appendix A.1: the edge inclusion is a cohomology isomorphism

The map is the actual inclusion into the total complex. Surjectivity and
injectivity are derived from diagonal elimination, in every degree.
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

def axisSpace : Submodule ℤ (Ambient C) where
  carrier := {x | OnAxis x}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {x y} hx hy := by intro p q; change x p (q+1)+y p (q+1)=0; rw [hx,hy,add_zero]
  smul_mem' z x hx := by intro p q; change z • x p (q+1)=0; rw [hx,smul_zero]

def total : GradedSubcomplex K.d where
  space := diagonal C
  stable _ := K.d_diagonal

theorem d_onAxis {x : Ambient C} (hx : OnAxis x) (hv : K.v x=0) : OnAxis (K.d x) := by
  intro p q
  rw [K.d_apply,hv]
  change K.h x p (q+1)+0=0
  rw [add_zero]
  cases p with
  | zero => rfl
  | succ p => rw [K.h_succ,hx,map_zero]

theorem v_d_zero {x : Ambient C} (hv : K.v x=0) : K.v (K.d x)=0 := by
  change K.v (K.h x+K.v x)=0
  rw [map_add,hv,map_zero,add_zero]
  have H := K.h_v x
  simpa only [hv,map_zero,zero_add] using H

def edge : GradedSubcomplex K.d where
  space m := diagonal C m ⊓ (axisSpace (C := C) ⊓ K.v.ker)
  stable _ {_} hx := ⟨K.d_diagonal hx.1,K.d_onAxis hx.2.1 hx.2.2,K.v_d_zero hx.2.2⟩

theorem edge_le_total (m : ℤ) : K.edge.space m ≤ K.total.space m := fun _ hx ↦ hx.1

variable (hV : K.ColumnsExact)

include hV in
theorem edge_representatives (m : ℕ) (x : K.total.cycles m) :
    ∃ y : K.edge.cycles m,∃ t : K.total.space ((m : ℤ)-1),y.val-x.val=K.d t.val := by
  have hdx : K.d x.val=0 := x.property.2
  have hx : x.val ∈ diagonal C m := x.property.1
  obtain ⟨t,ht,ha⟩ := K.normalize hV m x.val hx (by rw [hdx]; exact fun _ _ ↦ rfl)
  have hdt : K.d t ∈ diagonal C m := by
    have H := K.d_diagonal ht
    simpa only [sub_add_cancel] using H
  let y := x.val-K.d t
  have hdy : K.d y=0 := by dsimp [y]; rw [map_sub,hdx,K.d_square,sub_self]
  have hy : y ∈ K.edge.cycles m :=
    ⟨⟨(diagonal C _).sub_mem hx hdt,ha,K.vertical_zero_of_axis ha (by rw [hdy]; exact fun _ _ ↦ rfl)⟩,hdy⟩
  refine ⟨⟨y,hy⟩,⟨-t,(diagonal C _).neg_mem ht⟩,?_⟩
  change (x.val-K.d t)-x.val=K.d (-t)
  rw [map_neg]
  abel

include hV in
theorem edge_primitives (m : ℕ) (x : K.edge.cycles m)
    (hb : ∃ b : K.total.space ((m : ℤ)-1),K.d b.val=x.val) :
    ∃ u : K.edge.space ((m : ℤ)-1),K.d u.val=x.val := by
  obtain ⟨b,hb⟩ := hb
  cases m with
  | zero =>
    have hb0 : b.val=0 := by
      funext p q
      exact b.property p q (by omega)
    refine ⟨0,?_⟩
    change K.d 0=x.val
    exact hb0 ▸ hb
  | succ m =>
    have he : ((m+1 : ℕ) : ℤ)-1=(m : ℤ) := by omega
    have hbdiag : b.val ∈ diagonal C m := by
      intro p q hpq
      exact b.property p q (by omega)
    have hDb : OnAxis (K.d b.val) := by rw [hb]; exact x.property.1.2.1
    obtain ⟨t,ht,ha⟩ := K.normalize hV m b.val hbdiag hDb
    let u := b.val-K.d t
    have hdu : K.d u=x.val := by dsimp [u]; rw [map_sub,K.d_square,sub_zero,hb]
    have hdt : K.d t ∈ diagonal C m := by
      have H := K.d_diagonal ht
      simpa only [sub_add_cancel] using H
    have hu : u ∈ K.edge.space m :=
      ⟨(diagonal C _).sub_mem hbdiag hdt,ha,
        K.vertical_zero_of_axis ha (by rw [hdu]; exact x.property.1.2.1)⟩
    exact ⟨⟨u,he.symm ▸ hu⟩,hdu⟩

def edgeComparison (m : ℤ) : K.edge.Cohomology K.d_square m →ₗ[ℤ]
    K.total.Cohomology K.d_square m :=
  K.edge.inclusion K.d_square K.total K.edge_le_total m

def edgeComparisonEquiv (m : ℕ) : K.edge.Cohomology K.d_square m ≃ₗ[ℤ]
    K.total.Cohomology K.d_square m :=
  K.edge.inclusionEquiv K.d_square K.total K.edge_le_total m
    (K.edge_representatives hV m) (K.edge_primitives hV m)

theorem edgeComparisonEquiv_apply (m : ℕ) (x : K.edge.Cohomology K.d_square m) :
    K.edgeComparisonEquiv hV m x=K.edgeComparison m x := rfl

end ANNS.Integral.FirstQuadrant.Diagram
