module

public import ANNS.ChapterI.FirstQuadrantTranspose
public import ANNS.ChapterI.GradedSubcomplexMap

/-! # Natural maps of the actual total and edge quotients -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.FirstQuadrant

variable {C D : ℕ → ℕ → Type*}
    [∀ p q,AddCommGroup (C p q)] [∀ p q,Module ℂ (C p q)]
    [∀ p q,AddCommGroup (D p q)] [∀ p q,Module ℂ (D p q)]
    (K : Diagram C) (L : Diagram D)

structure Hom where
  component : ∀ p q,C p q →ₗ[ℂ] D p q
  horizontal : ∀ p q x,component (p+1) q (K.horizontal p q x)=L.horizontal p q (component p q x)
  vertical : ∀ p q x,component p (q+1) (K.vertical p q x)=L.vertical p q (component p q x)

namespace Hom
variable {K L} (f : Hom K L)

def ambient : Ambient C →ₗ[ℂ] Ambient D where
  toFun x p q := f.component p q (x p q)
  map_add' x y := by funext p q; exact (f.component p q).map_add _ _
  map_smul' z x := by funext p q; exact (f.component p q).map_smul _ _

theorem ambient_single (p q : ℕ) (x : C p q) :
    f.ambient (single C p q x)=single D p q (f.component p q x) := by
  classical
  funext i j
  by_cases hi : i=p
  · subst i
    by_cases hj : j=q
    · subst j; simp [ambient]
    · simp [ambient,single,hj]
  · simp [ambient,single,hi]

theorem ambient_h (x : Ambient C) : L.h (f.ambient x)=f.ambient (K.h x) := by
  funext p q
  cases p with
  | zero => exact ((f.component 0 q).map_zero).symm
  | succ p => exact (f.horizontal p q (x p q)).symm

theorem ambient_v (x : Ambient C) : L.v (f.ambient x)=f.ambient (K.v x) := by
  funext p q
  cases q with
  | zero => exact ((f.component p 0).map_zero).symm
  | succ q => exact (f.vertical p q (x p q)).symm

theorem ambient_d (x : Ambient C) : L.d (f.ambient x)=f.ambient (K.d x) := by
  change L.h (f.ambient x)+L.v (f.ambient x)=f.ambient (K.h x+K.v x)
  rw [map_add,f.ambient_h,f.ambient_v]

theorem ambient_total (m : ℤ) (x : Ambient C) (hx : x ∈ K.total.space m) :
    f.ambient x ∈ L.total.space m := by
  intro p q hpq
  change f.component p q (x p q)=0
  rw [hx p q hpq,map_zero]

theorem ambient_edge (m : ℤ) (x : Ambient C) (hx : x ∈ K.edge.space m) :
    f.ambient x ∈ L.edge.space m := by
  refine ⟨f.ambient_total m x hx.1,?_,?_⟩
  · intro p q
    change f.component p (q+1) (x p (q+1))=0
    rw [hx.2.1,map_zero]
  · change L.v (f.ambient x)=0
    rw [f.ambient_v,hx.2.2,map_zero]

def totalMap (m : ℤ) : K.total.Cohomology K.d_square m →ₗ[ℂ] L.total.Cohomology L.d_square m :=
  K.total.cohomologyMap L.total f.ambient f.ambient_d f.ambient_total K.d_square L.d_square m

def edgeMap (m : ℤ) : K.edge.Cohomology K.d_square m →ₗ[ℂ] L.edge.Cohomology L.d_square m :=
  K.edge.cohomologyMap L.edge f.ambient f.ambient_d f.ambient_edge K.d_square L.d_square m

theorem edge_inclusion_natural (m : ℤ) (x : K.edge.Cohomology K.d_square m) :
    f.totalMap m (K.edgeComparison m x)=L.edgeComparison m (f.edgeMap m x) :=
  K.edge.cohomologyMap_inclusion L.edge f.ambient f.ambient_d f.ambient_edge K.d_square L.d_square
    K.total L.total K.edge_le_total L.edge_le_total f.ambient_total m x

def transpose : Hom K.transpose L.transpose where
  component p q := f.component q p
  horizontal p q := f.vertical q p
  vertical p q := f.horizontal q p

theorem totalMap_transpose (m : ℤ) (x : K.total.Cohomology K.d_square m) :
    f.transpose.totalMap m (K.transposeTotalEquiv m x)=L.transposeTotalEquiv m (f.totalMap m x) := by
  obtain ⟨a,rfl⟩ := K.total.classOf_surjective K.d_square m x
  rfl

theorem opposite_inclusion_natural (m : ℤ) (x : K.transpose.edge.Cohomology K.transpose.d_square m) :
    f.totalMap m (K.oppositeEdgeComparison m x)=
      L.oppositeEdgeComparison m (f.transpose.edgeMap m x) := by
  apply (L.transposeTotalEquiv m).injective
  rw [← f.totalMap_transpose]
  change f.transpose.totalMap m (K.transposeTotalEquiv m
    ((K.transposeTotalEquiv m).symm (K.transpose.edgeComparison m x)))=
      L.transposeTotalEquiv m ((L.transposeTotalEquiv m).symm
        (L.transpose.edgeComparison m (f.transpose.edgeMap m x)))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact f.transpose.edge_inclusion_natural m x

theorem edgeEquiv_natural (hK : K.ColumnsExact) (hK' : K.transpose.ColumnsExact)
    (hL : L.ColumnsExact) (hL' : L.transpose.ColumnsExact) (m : ℕ)
    (x : K.edge.Cohomology K.d_square m) :
    f.transpose.edgeMap m (K.edgeEquiv hK hK' m x)=L.edgeEquiv hL hL' m (f.edgeMap m x) := by
  apply (L.oppositeEdgeComparisonEquiv hL' m).injective
  change L.oppositeEdgeComparison m (f.transpose.edgeMap m (K.edgeEquiv hK hK' m x))=
    L.oppositeEdgeComparison m (L.edgeEquiv hL hL' m (f.edgeMap m x))
  rw [← f.opposite_inclusion_natural,K.edgeEquiv_via_total,L.edgeEquiv_via_total]
  exact f.edge_inclusion_natural m x

end Hom
end ANNS.FirstQuadrant
