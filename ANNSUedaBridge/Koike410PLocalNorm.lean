module

public import ANNSUedaBridge.Koike410PNorm

/-! # ANNS V.4.10. Local factorization and comparison with the standard divisor section -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

variable {t : D.Reduction} (P : Gauge t.unit) {a : X} {z : X × ℂ}

theorem value_put (h : x ∈ t.unit.U (i,a)) (v : ℂ) :
    P.ψ (D.put i (x,v)) = ‖scale t i a x * v + P.h (i,a) x‖ := by
  have hm : t.unit.π (D.put i (x,v)) ∈ t.unit.U (i,a) := by
    change D.π _ ∈ _
    rwa [D.proj i x _ h.1]
  rw [P.local_value hm,Gauge.q,t.read]
  change ‖_ * _ + P.h (i,a) (D.π _)‖ = _
  rw [D.proj i x _ h.1,D.coord i x _ h.1]
  rfl

theorem weight_eq (h : x ∈ t.unit.U (i,a)) {v : ℂ} (hv : v ≠ 0) :
    weight P i a (x,v) = ‖v‖ ^ 2 * (1 + P.ψ (D.put i (x,v⁻¹)) ^ 2) := by
  have e : vector P i a (x,v) = v * (scale t i a x * v⁻¹ + P.h (i,a) x) := by
    rw [mul_add,mul_left_comm v, mul_inv_cancel₀ hv,mul_one]
    rfl
  rw [weight,e,norm_mul,mul_pow,mul_add,mul_one,value_put P h]

theorem norm_param (h : z.1 ∈ t.unit.U (i,a)) :
    radius P (param D i z) = ‖z.2‖ * frameNorm P i a z := by
  rcases z with ⟨x,v⟩
  change x ∈ t.unit.U (i,a) at h
  by_cases hv : v = 0
  · subst v
    rw [param_zero,radius_infinity]
    simp
  rw [param_ne _ _ _ hv, radius_embed,frameNorm,weight_eq P h hv,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),mul_inv_rev]
  change _ = ‖v‖ * _
  rw [mul_left_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),mul_one]

variable [T2Space X] [T2Space Y]

theorem infinity_charts : InfinityCharts D (embed D) (radius P) := by
  constructor
  intro i x hx
  have h : (x,(0 : ℂ)).1 ∈ t.unit.U (i,x) := ⟨hx,t.mem x⟩
  refine ⟨param D i,frameNorm P i x,param_continuous hx,?_,
    frame_continuous P h,frame_pos P h,?_⟩
  · rw [param_zero];exact outside D x
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((t.unit.U (i,x)).isOpen.mem_nhds h)] with z hz
  exact ⟨norm_param P hz,fun _ hv => param_ne D i z.1 hv⟩

end Projective

end
end ANNS.ChapterV.Affine
