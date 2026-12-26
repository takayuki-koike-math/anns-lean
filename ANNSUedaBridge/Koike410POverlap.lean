module

public import ANNSUedaBridge.Koike410PChart

/-! # ANNS V.4.10. Nonvanishing denominator for the transition between two reciprocal charts -/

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

theorem slope_ne (hi : x ∈ D.U i) (hj : x ∈ D.U j) : slope D i j x ≠ 0 :=
  left_ne_zero_of_mul_eq_one
    (invert (L := L) (D.d i) (D.d j) (D.within i hi) (D.within j hj))

theorem slope_good (hi : x ∈ D.U i) (hj : x ∈ D.U j) : A.Good (slope D i j) x :=
  (D.d i).coefficient_good (D.d j) 0 0 (D.within i hi) (D.within j hj)

def den (D : Presentation B J L) (i j : J) (p : X × ℂ) : ℂ :=
  slope D i j p.1 + D.a i j p.1 * p.2

theorem den_affine (hi : x ∈ D.U i) (hj : x ∈ D.U j) {v : ℂ} (h : v ≠ 0) :
    den D i j (x,v) = D.w i (D.put j (x,v⁻¹)) * v := by
  rw [D.change i j _ (by rwa [D.proj j x _ hj]) (by rwa [D.proj j x _ hj]),
    D.proj j x _ hj,D.coord j x _ hj,add_mul,mul_assoc,inv_mul_cancel₀ h,mul_one]
  rfl

theorem base_param (hj : x ∈ D.U j) (v : ℂ) :
    base D (param D j (x,v)) = x := base_write hj (atZero v)

variable [T2Space X] [T2Space Y]

theorem overlap {p : X × ℂ} (hj : p.1 ∈ D.U j) :
    param D j p ∈ (chart D i).source ↔ p.1 ∈ D.U i ∧ den D i j p ≠ 0 := by
  rcases p with ⟨x,v⟩
  change x ∈ D.U j at hj
  by_cases h : v = 0
  · subst v
    rw [param_zero,infinity_source]
    exact ⟨fun a => ⟨a,by simpa only [den,mul_zero,add_zero] using slope_ne a hj⟩,And.left⟩
  rw [param_ne D j x h,embed_source,D.proj _ _ _ hj]
  exact ⟨fun b => ⟨b.1,(den_affine b.1 hj h).symm ▸ mul_ne_zero b.2 h⟩,
    fun b => ⟨b.1,fun a => b.2 ((den_affine b.1 hj h).trans (by rw [a,zero_mul]))⟩⟩

theorem transition_chart {p : X × ℂ} (hj : p.1 ∈ D.U j)
    (b : param D j p ∈ (chart D i).source) :
    chart D i (param D j p) = (p.1,p.2 / den D i j p) := by
  obtain ⟨hi,hv⟩ := (overlap hj).mp b
  rcases p with ⟨x,v⟩
  change x ∈ D.U j at hj
  change x ∈ D.U i at hi
  by_cases h : v = 0
  · subst v
    rw [param_zero,chart_infinity hi]
    simp only [zero_div]
  rw [param_ne _ _ _ h] at b ⊢
  obtain ⟨a,c⟩ := (embed_source _).mp b
  rw [chart_embed a c,D.proj _ _ _ hj,den_affine hi hj h]
  exact congrArg (Prod.mk x) (by
    change _ = v / _
    rw [div_eq_mul_inv,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ h,one_mul])

end Projective

end
end ANNS.ChapterV.Affine
