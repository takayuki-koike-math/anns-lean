module

public import ANNS.ChapterIII.TangentMetricDual

/-! # ANNS v1.2 p.517, III.2.178. The metric dual in any holomorphic frame -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

open Set Filter ANNS.ChapterIII
open scoped Topology Classical ENat
namespace ANNS.ChapterIII.ComplexGeometry.CurveMetricDual

open ComplexTangent TopologicalSpace Atlas HolBundle HolBundle.Presentation KodairaEmbedding
open CurveLocalOrder
open scoped ContDiff ComplexConjugate ComplexOrder
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    (η : Global (Tangent.cotangent b)) (g : (Tangent.bundle b).data.Metric)
    {i x : X}



variable (a : (Tangent.bundle b).data.Display)

def differentialIn (y : X) : ℂ := covector b η y (a.basisVector y 0)

def normIn (y : X) : ℂ := g.form y (a.basisVector y 0) (a.basisVector y 0)

theorem normIn_ne (hx : x ∈ a.base) : normIn b g a x ≠ 0 := by
  apply ne_of_gt
  apply g.pos
  intro hz
  have h : a.frame.read x (a.basisVector x 0) = Pi.single 0 1 :=
    a.frame.read_write (a.valid hx) _
  rw [hz,map_zero] at h
  exact zero_ne_one ((congrFun h 0).trans (Pi.single_eq_same _ _))

theorem differentialIn_good (hx : x ∈ a.base) :
    A.Good (differentialIn b η a) x := by
  have hv := good_pi.mp (((Tangent.bundle b).data.good_iff (i:=x) (b.mem x)).mp
    (a.frame.column_good (a.valid hx) 0)) 0
  have hf := coefficient_good (Tangent.cotangent b) η (j:=x) (b.mem x)
  apply (hf.smul hv).congr
  filter_upwards [(b.coord x).open_source.eventually_mem (b.mem x)] with y hy
  exact (evaluate b η hy (a.basisVector y 0)).symm

theorem display_value (hx : x ∈ a.base) :
    a.frame.read x (W b η g x) 0 = conj (differentialIn b η a x / normIn b g a x) := by
  have hw := a.frame.write_read (a.valid hx) (W b η g x)
  rw [a.basis_expand,Fin.sum_univ_one] at hw
  have h := W_spec b η g x (a.basisVector x 0)
  rw [← hw,map_smulₛₗ,smul_eq_mul] at h
  have he : differentialIn b η a x / normIn b g a x = conj (a.frame.read x (W b η g x) 0) :=
    (div_eq_iff (normIn_ne b g a hx)).mpr h
  rw [he,starRingEnd_apply,starRingEnd_apply,star_star]

end ANNS.ChapterIII.ComplexGeometry.CurveMetricDual
