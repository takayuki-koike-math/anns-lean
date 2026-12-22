module

public import ANNS.ChapterIII.TangentMetricSmooth
public import ANNS.ChapterIII.TangentIdentification

/-! # ANNS v1.2 p.517, III.2.178. The real vector field in the normalization of Remark III.1.1 -/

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



/-- W has complex tangent coefficients in the ∂/∂z frame. In the
underlying real tangent chart the representative of (W + bar W)/2
has half those coefficients. -/
def V (y : X) : (Tangent.bundle b).V y := (1/2:ℂ) • W b η g y

def W10 (i x : X) : T10 1 :=
  (1/2:ℂ) • to10 1 ((Tangent.bundle b).data.read i x (W b η g x))

theorem W10_coordinates (i x : X) :
    (W10 b η g i x).val =
      ComplexTangent.partialZ ((Tangent.bundle b).data.read i x (W b η g x)) := rfl

theorem W10_dz (i x : X) :
    dz (W10 b η g i x).val = (Tangent.bundle b).data.read i x (W b η g x) := by
  rw [W10_coordinates,dz_partialZ]

theorem V_real (i x : X) :
    realIn ((Tangent.bundle b).data.read i x (V b η g x)) =
      (1/2:ℂ) • ((W10 b η g i x).val + ComplexTangent.bar (W10 b η g i x).val) := by
  rw [← realIn_inv,W10,map_smul,ContinuousLinearEquiv.symm_apply_apply,V,map_smul]

theorem V_component (i x : X) :
    component b i x (V b η g x) = (1/2:ℂ) * component b i x (W b η g x) := by
  rw [component,V,map_smul,Pi.smul_apply,smul_eq_mul]
  rfl

theorem V_zero (x : X) : V b η g x = 0 ↔ ev (Tangent.cotangent b) x η = 0 := by
  rw [V,smul_eq_zero,or_iff_right (by norm_num : (1/2:ℂ) ≠ 0),W_zero]

open Bidegree
theorem V_smooth :
    (Tangent.bundle b).data.IsSmoothSection ⊤ (fun y ↦ V b η g y.val) := by
  intro u
  have hc := (contDiffOn_const (c:=(1/2:ℂ))).mul (smooth_rep b η g u.val)
  refine ⟨fun _ ↦ Bidegree.ofSmooth _ hc,?_⟩
  intro x hx j
  rw [Subsingleton.elim j 0]
  refine (ofSmooth_eq _ hc (u.val.to_domain hx)).eq_of_nhds.trans ?_
  change (1/2:ℂ) * u.val.frame.read (u.val.e.symm (u.val.e x))
    (W b η g (u.val.e.symm (u.val.e x))) 0 = u.val.frame.read x (V b η g x) 0
  rw [u.val.e.left_inv (u.val.source hx),V,map_smul,Pi.smul_apply,smul_eq_mul]

def realField : (Tangent.bundle b).data.SmoothSection ⊤ := ⟨_,V_smooth b η g⟩

end ANNS.ChapterIII.ComplexGeometry.CurveMetricDual
