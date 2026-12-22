module

public import ANNS.ChapterIII.UedaPullModel
public import ANNS.ChapterIII.JetUniformError

/-! # ANNS V.4.6. Restriction of the smooth correction to the center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2630000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open TopologicalSpace ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set Wirtinger Levi NormalJet NormalJet.Patches
open AnalyticGeometry.Intersection.CurveChange
open scoped Topology Manifold ContDiff ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {J : Type} {m k : ℕ} {B : IsSubmanifold A S} {P : Patches A S J 1}
    {x : X} {z : S} {i : J} {t ε δ : ℝ}

namespace PolarJets

variable (R : PolarJets B P m)

def axis : ℂ →L[ℂ] ℂ × ℂ := ContinuousLinearMap.inl ℂ ℂ ℂ

theorem at_center (hi : z ∈ P.U i) :
    R.regularPart i (adapted P i z.val) = -R.v i z := by
  obtain ⟨C,_,e⟩ := (R.error i z hi).estimate
  have he := e.self_of_nhds
  rw [P.zero hi,norm_zero,zero_pow (Nat.succ_ne_zero _),mul_zero] at he
  have he' := norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
  simp only [regularPart,lower,rest,Function.comp_apply,(adapted P i).left_inv (admitted hi),
    he',add_zero,R.equation,P.here hi,P.zero hi,Coeff.eval_zero,R.center i hi]

theorem axis_germ (hi : z ∈ P.U i) :
    co (R.regularPart i) ∘ axis =ᶠ[𝓝 (tangentChart P i z)]
      (fun u => -(barPart P i (R.cover.hol i) u + barPart P i (R.cover.anti i) u)) := by
  let d := tangentChart P i
  have h : z ∈ d.source := tangent_mem hi
  filter_upwards [d.open_target.eventually_mem (d.map_source h),
    (d.tendsto_symm h).eventually ((P.U i).isOpen.eventually_mem hi)] with u hu hv
  have he : axis u = adapted P i (d.symm u).val := by
    rw [adapted_eq hv]
    exact Prod.ext (d.right_inv hu).symm rfl
  change conj (R.regularPart i (axis u)) = -(conj (R.cover.hol i (d.symm u)) +
    conj (R.cover.anti i (d.symm u)))
  rw [he,R.at_center hv,R.cover.eq i hv,Pi.add_apply,map_neg,map_add]

theorem first_germ (hi : z ∈ P.U i) :
    AnalyticAt ℂ (R.cover.hol i ∘ (tangentChart P i).symm) (tangentChart P i z) := by
  have h : AnalyticAt ℂ (R.cover.hol i ∘ (P.frame i).chart.symm) ((P.frame i).chart z) :=
    (good_iff (B.admits (P.frame i)) (P.inside i hi)).mp (R.cover.first i z hi)
  change AnalyticAt ℂ ((R.cover.hol i ∘ (P.frame i).chart.symm) ∘ coordOne.symm)
    (coordOne ((P.frame i).chart z))
  exact h.comp_of_eq (coordOne.symm.analyticAt _) (coordOne.symm_apply_apply _)

theorem axis_derivative (hi : z ∈ P.U i) :
    D (co (R.regularPart i) ∘ axis) (tangentChart P i z) 1 =
      -deriv (barPart P i (R.cover.anti i)) (tangentChart P i z) := by
  have hu := (R.first_germ hi).differentiableAt
  have hv := (barPart_analytic hi (R.cover.second i z hi)).differentiableAt
  have h₁ : DifferentiableAt ℝ (barPart P i (R.cover.hol i)) (tangentChart P i z) :=
    smooth_conj (hu.restrictScalars ℝ)
  have h₂ := hv.restrictScalars ℝ
  have hz : D (barPart P i (R.cover.hol i)) (tangentChart P i z) 1 = 0 := by
    change D (fun x => conj ((R.cover.hol i ∘ (tangentChart P i).symm) x)) _ 1 = 0
    rw [D_conj (hu.restrictScalars ℝ),Db_holomorphic hu,map_zero]
  rw [D_congr (R.axis_germ hi)]
  have hn : ∀ (f : ℂ → ℂ) (y : ℂ), D (fun a => -f a) y 1 = -D f y 1 := by
    intro f y
    simp only [D,fderiv_fun_neg,neg_apply]
    ring
  rw [hn,d_add h₁ h₂,hz,zero_add,D_holomorphic hv]
  rfl

end PolarJets

end ANNS.ChapterIII.UedaLevi
