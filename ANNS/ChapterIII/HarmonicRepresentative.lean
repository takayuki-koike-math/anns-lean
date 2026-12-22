module

public import ANNS.ChapterIII.CurrentTraceEquality
public import ANNS.ChapterIII.PshAlgebra

/-! # ANNS III.2.100. The two plurisubharmonic representatives have no poles and are opposite everywhere -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}

theorem opposite (hu : RepOn Ω f u) (hv : RepOn Ω (-f) v) :
    ∃ r : H n → ℝ, Pluriharmonic.On Ω (lift r) ∧
      EqOn u (Plane.ofReal r) Ω ∧ EqOn v (Plane.ofReal (-r)) Ω ∧
      f =ᵐ[MeasureTheory.volume.restrict (Ω : Set (H n))] r := by
  have hs : EqOn (u + v) (fun _ ↦ (0:WithBot ℝ)) Ω := by
    apply unique_ae (μ := MeasureTheory.volume) Ω.isOpen (hu.psh.add hv.psh Ω.isOpen) (constant _ _)
    filter_upwards [hu.ae,hv.ae] with z h₁ h₂
    simp only [Pi.add_apply,h₁,h₂,Plane.ofReal,Pi.neg_apply,← WithBot.coe_add,
      add_neg_cancel,WithBot.coe_zero]
  let r := realValue u
  have he (x) (hx : x ∈ Ω) :
      u x = Plane.ofReal r x ∧ v x = Plane.ofReal (-r) x := by
    have h : u x + v x = 0 := hs hx
    cases hu' : u x with
    | bot => simp [hu'] at h
    | coe a =>
      cases hv' : v x with
      | bot => simp [hv'] at h
      | coe b =>
        rw [hu',hv',← WithBot.coe_add,← WithBot.coe_zero,WithBot.coe_eq_coe] at h
        simp only [r,Plane.ofReal,realValue,hu',Pi.neg_apply,WithBot.unbotD_coe,
          eq_neg_of_add_eq_zero_right h,and_self]
  have he₁ : EqOn u (Plane.ofReal r) Ω := fun x hx ↦ (he x hx).1
  have he₂ : EqOn v (Plane.ofReal (-r)) Ω := fun x hx ↦ (he x hx).2
  refine ⟨r,(Mollifier.lemma_2_84 Ω.isOpen).mpr
    ⟨hu.psh.congr Ω.isOpen he₁,hv.psh.congr Ω.isOpen he₂⟩,he₁,he₂,?_⟩
  filter_upwards [hu.ae,ae_restrict_mem Ω.isOpen.measurableSet] with y hy hy'
  exact WithBot.coe_eq_coe.mp (hy.symm.trans (he₁ hy'))

theorem difference (hf : L1 Ω f) (hg : L1 Ω g)
    (he : hessianCurrent Ω f = hessianCurrent Ω g) :
    ∃ r : H n → ℝ, Pluriharmonic.On Ω (lift r) ∧
      (f-g) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (H n))] r := by
  obtain ⟨hp,hm⟩ := (hessian_eq_iff hf hg).mp he
  obtain ⟨u,hu⟩ := (weak_iff (hf.sub hg)).mp hp
  obtain ⟨v,hv⟩ := (weak_iff (hg.sub hf)).mp hm
  rw [← neg_sub] at hv
  obtain ⟨r,hr,_,_,ha⟩ := opposite hu hv
  exact ⟨r,hr,ha⟩

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
