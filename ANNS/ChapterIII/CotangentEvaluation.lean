module

public import ANNS.ChapterIII.CurveSectionMultiplicity
public import ANNS.ChapterIII.TangentCoordinateFrames
public import ANNS.ChapterIII.SerreTangentMetric

/-! # ANNS v1.2 p.517, III.2.178. The coefficient of a differential evaluates the tangent vector -/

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



abbrev covector (y : X) : Module.Dual ℂ ((Tangent.bundle b).V y) :=
  ev (Tangent.cotangent b) y η

abbrev localForm (j y : X) : ℂ := coefficient (Tangent.cotangent b) η j y

def basisAt (j y : X) : (Tangent.bundle b).V y :=
  (Tangent.bundle b).data.write j y (Pi.single 0 1)

def component (i x : X) (v : (Tangent.bundle b).V x) : ℂ :=
  (Tangent.bundle b).data.read i x v 0

theorem basis_component (hi : x ∈ (b.coord i).source) :
    component b i x (basisAt b i x) = 1 := by
  rw [component,basisAt,(Tangent.bundle b).data.read_write (i:=i) hi,Pi.single_eq_same]

theorem basis_ne (hi : x ∈ (b.coord i).source) : basisAt b i x ≠ 0 := by
  intro h
  have he := basis_component b hi
  rw [h,component,map_zero,Pi.zero_apply] at he
  exact zero_ne_one he

theorem expansion (hi : x ∈ (b.coord i).source) (v : (Tangent.bundle b).V x) :
    component b i x v • basisAt b i x = v := by
  have hv : component b i x v • (Pi.single 0 1 : H 1) = (Tangent.bundle b).data.read i x v := by
    funext j
    rw [Subsingleton.elim j 0,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    rfl
  rw [basisAt,← map_smul,hv,(Tangent.bundle b).data.write_read (i:=i) hi]

theorem evaluate (hi : x ∈ (b.coord i).source) (v : (Tangent.bundle b).V x) :
    covector b η x v = localForm b η i x * component b i x v := by
  have h := Dual.pairing (Tangent.bundle b).data (i:=i) (x:=x) hi (covector b η x) v
  rw [dotProduct,Fin.sum_univ_one] at h
  exact h.symm

theorem evaluate_basis (hi : x ∈ (b.coord i).source) :
    covector b η x (basisAt b i x) = localForm b η i x := by
  rw [evaluate b η hi,basis_component b hi,mul_one]

end ANNS.ChapterIII.ComplexGeometry.CurveMetricDual
