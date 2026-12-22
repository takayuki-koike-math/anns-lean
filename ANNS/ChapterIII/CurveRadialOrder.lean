module

public import ANNS.ChapterIII.LineOrder
public import ANNS.ChapterIII.ComplexTangent

/-! # ANNS v1.2 p.517, III.2.178. The order in one centered complex coordinate -/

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
namespace ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder

open ComplexTangent VanishingOrder


open scoped Weierstrass

def axis : H 1 := fun _ ↦ 1

theorem ray_scale (v : H 1) (z : ℂ) : ray v z = ray axis (z * v 0) := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [ray,axis]

theorem radial_minimum (a : Oka.HolGerm (H 1)) (v : H 1) : radial a axis ≤ radial a v := by
  let g (z : ℂ) := z * v 0
  have hg : AnalyticAt ℂ g 0 := analyticAt_id.mul analyticAt_const
  have h0 : g 0 = 0 := zero_mul _
  have he : (a.representative ∘ ray v) = (a.representative ∘ ray axis) ∘ g :=
    funext fun t ↦ congrArg a.representative (ray_scale v t)
  have h₁ : 1 ≤ analyticOrderAt (fun z ↦ g z - g 0) 0 :=
    Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr
      (analyticOrderAt_ne_zero.mpr ⟨hg.sub analyticAt_const,sub_self _⟩))
  have hf : AnalyticAt ℂ (a.representative ∘ ray axis) (g 0) := by
    rw [h0]
    exact analytic_radial a axis
  unfold radial
  rw [he,hf.analyticOrderAt_comp hg,h0]
  rw [h0] at h₁
  exact le_mul_of_one_le_right (by exact bot_le) h₁

theorem axis_order (a : Oka.HolGerm (H 1)) : pointOrder a = radial a axis := by
  apply le_antisymm (pointOrder_le_radial a axis)
  rw [show pointOrder a = ⨅ v, radial a v from
    ENat.eq_of_forall_natCast_le_iff fun _ ↦ by rw [le_pointOrder_iff,le_iInf_iff]]
  exact le_iInf (radial_minimum a)

def scalarLine (p : H 1) (z : ℂ) : H 1 := ray axis z + p

theorem scalarLine_zero (p : H 1) : scalarLine p 0 = p := by
  rw [scalarLine,ray_zero,zero_add]

theorem scalarLine_analytic (p : H 1) : AnalyticAt ℂ (scalarLine p) 0 :=
  (ray_analytic axis).add analyticAt_const

theorem at_center {f : H 1 → ℂ} {p : H 1} (hf : AnalyticAt ℂ f p) :
    pointOrder (Oka.germAt f p hf) = analyticOrderAt (f ∘ scalarLine p) 0 := by
  rw [axis_order]
  exact radial_of (a:=Oka.germAt f p hf) (f:=fun z ↦ f (z+p)) rfl axis

end ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder
