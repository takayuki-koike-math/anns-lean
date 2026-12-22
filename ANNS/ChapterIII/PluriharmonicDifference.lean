module

public import ANNS.ChapterIII.HarmonicRepresentative

/-! # ANNS III.2.100. Zero distributional complex Hessian is exactly a pluriharmonic representative -/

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

theorem of_difference (hf : L1 Ω f) (hg : L1 Ω g)
    (hr : Pluriharmonic.On Ω (lift r))
    (he : (f-g) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (H n))] r) :
    hessianCurrent Ω f = hessianCurrent Ω g := by
  obtain ⟨hp,hm⟩ := (Mollifier.lemma_2_84 Ω.isOpen).mp hr
  apply (hessian_eq_iff hf hg).mpr
  constructor
  · apply weak_of_psh (hf.sub hg) hp
    filter_upwards [he] with z hz
    exact congrArg (fun y : ℝ ↦ (y : WithBot ℝ)) hz.symm
  · apply weak_of_psh (hg.sub hf) hm
    filter_upwards [he] with z hz
    change (↑(-r z) : WithBot ℝ) = ↑((g-f) z)
    rw [← hz,← Pi.neg_apply,neg_sub]

theorem equal_iff_pluri (hf : L1 Ω f) (hg : L1 Ω g) :
    hessianCurrent Ω f = hessianCurrent Ω g ↔
      ∃ r : H n → ℝ,Pluriharmonic.On Ω (lift r) ∧
        (f-g) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (H n))] r :=
  ⟨difference hf hg,fun ⟨_,hr,he⟩ ↦ of_difference hf hg hr he⟩

def Shift (U : Set (H n)) (u v : H n → WithBot ℝ) : Prop :=
  ∃ r : H n → ℝ,Pluriharmonic.On U (lift r) ∧ EqOn u (v + Plane.ofReal r) U

theorem shift_iff (hf : L1 Ω f) (hg : L1 Ω g)
    (hu : RepOn Ω f u) (hv : RepOn Ω g v) :
    hessianCurrent Ω f = hessianCurrent Ω g ↔ Shift Ω u v := by
  rw [equal_iff_pluri hf hg]
  constructor
  · rintro ⟨r,hr,ha⟩
    have hp := ((Mollifier.lemma_2_84 Ω.isOpen).mp hr).1
    refine ⟨r,hr,hu.unique ⟨hv.psh.add hp Ω.isOpen,?_⟩ Ω.isOpen⟩
    filter_upwards [hv.ae,ha] with z he h
    simp only [Pi.add_apply,he,Plane.ofReal,← h,Pi.sub_apply,← WithBot.coe_add,
      add_sub_cancel]
  rintro ⟨r,hr,he⟩
  refine ⟨r,hr,?_⟩
  filter_upwards [hu.ae,hv.ae,ae_restrict_mem Ω.isOpen.measurableSet] with z hu' hv' hz
  have e := he hz
  rw [hu',Pi.add_apply,hv',Plane.ofReal,Plane.ofReal,Plane.ofReal,
    ← WithBot.coe_add,WithBot.coe_eq_coe] at e
  rw [Pi.sub_apply,e,add_sub_cancel_left]

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
