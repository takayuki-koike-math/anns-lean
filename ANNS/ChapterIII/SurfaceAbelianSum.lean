module

public import ANNS.ChapterIII.SurfaceDegreeEquivalence
public import ANNS.ChapterI.IntegralCoefficientMaps

/-! # ANNS III.2.141. The fundamental sum with arbitrary abelian coefficients -/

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

variable {G : Type} [AddCommGroup G]

def get (p : Cochain U G 1) (i j : ι) : G :=
  if h : ∃ x,x ∈ U i ∧ x ∈ U j then
    p (two h.choose_spec.1 h.choose_spec.2) else 0

theorem get_pair (p : Cochain U G 1) (t : Tuple U 1) :
    get p (t.val 0) (t.val 1) = p t := by
  obtain ⟨x,hx⟩ := t.property
  rw [get,dite_eq_left ⟨x,hx 0,hx 1⟩]
  exact congrArg p (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

variable [LinearOrder ι]

def index (t : Face U) : Tuple U 2 :=
  three t.common.choose_spec.1 t.common.choose_spec.2.1 t.common.choose_spec.2.2

theorem triple (t : Face U) (p : Cochain U G 1) :
    coboundary U G 1 p (index t) = get p t.b t.c - get p t.a t.c + get p t.a t.b := by
  let v := index t
  rw [coboundary_apply]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,pow_zero,
    one_smul,show (-1 : ℤ) ^ (0+1) = -1 by decide,neg_smul,add_zero,
    show (-1 : ℤ) ^ (0+1+1) = 1 by decide]
  change p (omitIndex U 0 v) + (-p (omitIndex U 1 v) + p (omitIndex U 2 v)) = _
  rw [← get_pair p (omitIndex U 0 v),← get_pair p (omitIndex U 1 v),
    ← get_pair p (omitIndex U 2 v),sub_eq_add_neg,add_assoc]
  rfl

theorem triple_edge [Fintype ι] (t : Face U) (p : Cochain U G 1) :
    coboundary U G 1 p (index t) = ∑ e : Edge ι,incidence t e • get p e.1 e.2 := by
  have m (i j : ι) : ∑ e : Edge ι,unitEdge e i j • get p e.1 e.2 = get p i j := by
    simp [unitEdge,ite_smul]
  rw [triple]
  simp only [incidence,add_smul,sub_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib,m]

namespace Orientation
variable (o : Orientation U) [Finite ι]

def sum (G : Type) [AddCommGroup G] : Cochain U G 2 →ₗ[ℤ] G where
  toFun a := ∑ t : Face U, o.sign t • a (index t)
  map_add' a b := by simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' z a := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => smul_comm _ _ _

theorem sum_d (p : Cochain U G 1) : o.sum G (coboundary U G 1 p) = 0 := by
  let _ := Fintype.ofFinite ι
  change ∑ t : Face U,o.sign t • (coboundary U G 1 p (index t)) = _
  simp only [triple_edge,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun e _ => by
    rw [← Finset.sum_smul,o.edge_sum,zero_smul]

def integrate (G : Type) [AddCommGroup G] : CechComplexCoefficients.Cohomology U G 2 →ₗ[ℤ] G :=
  (boundaries (coboundary U G) (coboundary_coboundary U G) 2).liftQ
    ((o.sum G).comp (cycles (coboundary U G) 2).subtype) (by
      rintro _ ⟨v,rfl⟩
      exact o.sum_d v)

theorem integer_change (f : ℤ →ₗ[ℤ] G) (a : H₂ U) :
    o.integrate G (CechComplexCoefficients.coefficientCohomology U f 2 a) =
      f (o.degreeEquiv a) := by
  obtain ⟨z,rfl⟩ := onto U a
  change ∑ t : Face U,o.sign t • f (z.val (index t)) = _
  rw [degree_eval,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  change _ = f (o.sign t • value z.val t.a t.b t.c)
  rw [map_smul]
  exact congrArg (fun a => o.sign t • f a) (value_eq z.val (index t)).symm

end Orientation

end ANNS.ChapterIII.SurfaceDegree