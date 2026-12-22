module

public import ANNS.ChapterIII.SurfaceEdgeIncidence

/-! # ANNS III.2.141. The fundamental sum descends to cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.SurfaceDegree

open ANNS.CechCochains ANNS.Integral ANNS.Integral.NonnegativeCohomology

variable {X ι : Type} {U : ι → Set X} {i j k l : ι} {x : X}
set_option backward.defeqAttrib.useBackward true

abbrev H₂ (U : ι → Set X) := CechComplexCoefficients.Cohomology U ℤ 2

abbrev projection (U : ι → Set X) : Z U →ₗ[ℤ] H₂ U :=
  classOf (δ U) (coboundary_coboundary U ℤ) 2

theorem onto (U : ι → Set X) : Surjective (projection U) :=
  (boundaries (δ U) (coboundary_coboundary U ℤ) 2).mkQ_surjective

theorem project_eq [LinearOrder ι] (a b : Z U) (v : C U 1)
    (h : evaluate U (a.val - b.val) = evaluate U (δ U 1 v)) : projection U a = projection U b := by
  obtain ⟨w,hw⟩ := exact_of_faces (a-b) v h
  exact (Submodule.Quotient.eq (boundaries (δ U) (coboundary_coboundary U ℤ) 2)).mpr
    (show a-b ∈ (boundary (δ U) (coboundary_coboundary U ℤ) 1).range from ⟨w,Subtype.ext hw⟩)

variable [LinearOrder ι]

theorem incidence_sum [Fintype ι] (v : C U 1) (t : Face U) :
    evaluate U (δ U 1 v) t = ∑ e : Edge ι,incidence t e * pair v e.1 e.2 := by
  obtain ⟨x,hi,hj,hk⟩ := t.common
  have m (i j : ι) : ∑ e : Edge ι,unitEdge e i j * pair v e.1 e.2 = pair v i j := by
    simp [unitEdge,ite_mul]
  rw [show evaluate U (δ U 1 v) t = _ from value_boundary v hi hj hk]
  simp only [incidence,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,m]

namespace Orientation
variable (o : Orientation U) [Finite ι]

def fundamental : C U 2 →ₗ[ℤ] ℤ where
  toFun v := ∑ t : Face U, o.sign t * evaluate U v t
  map_add' v w := by simp only [map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' z v := by
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

theorem annihilates (v : C U 1) : o.fundamental (δ U 1 v) = 0 := by
  let _ := Fintype.ofFinite ι
  change ∑ t : Face U,o.sign t * evaluate U (δ U 1 v) t = _
  simp only [incidence_sum,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun e _ => by
    rw [← Finset.sum_mul,o.edge_sum,zero_mul]

def pairing : H₂ U →ₗ[ℤ] ℤ :=
  (boundaries (δ U) (coboundary_coboundary U ℤ) 2).liftQ
    (o.fundamental.comp (cycles (δ U) 2).subtype) (by
      rintro _ ⟨v,rfl⟩
      exact o.annihilates v)

theorem pairing_apply (a : Z U) :
    o.pairing (projection U a) = ∑ t : Face U,o.sign t * value a.val t.a t.b t.c := rfl

end Orientation

end ANNS.ChapterIII.SurfaceDegree