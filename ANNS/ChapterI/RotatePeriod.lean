module

public import ANNS.ChapterI.RotateComponents
public import ANNS.ChapterI.CirclePowerDegree

/-! # Identifying the period and the connected covering over each orbit
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.AlgebraicTopology.CircleSuspension

open ANNS.CousinData ANNS.CousinData.Flat

variable (θ : ℝ) (z : ℂ)

def period : ℕ := if z = 0 then 1 else orderOf (circleCover θ)

theorem kernel (s t : ℝ) : param θ z s = param θ z t ↔
    ∃ k : ℤ,t = s + (period θ z : ℝ) * k := by
  rw [param_eq]
  have h (m : ℤ) : (z = 0 ∨ (orderOf (circleCover θ) : ℤ) ∣ m) ↔ (period θ z : ℤ) ∣ m := by
    by_cases hz : z = 0 <;> simp [period,hz]
  constructor
  · rintro ⟨m,rfl,hm⟩
    obtain ⟨k,rfl⟩ := (h m).mp hm
    exact ⟨k,by push_cast; rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,by push_cast; rfl,(h _).mpr ⟨k,rfl⟩⟩

def rescale : C(ℝ,Leaf θ z) :=
  ⟨fun s ↦ param θ z (period θ z * s),(param θ z).continuous.comp (by fun_prop)⟩

variable {θ z} (h : 0 < period θ z)
include h

theorem rescale_quotient : IsQuotientMap (rescale θ z) :=
  (param_quotient θ z).comp (Homeomorph.mulLeft₀ (period θ z : ℝ)
    (by exact_mod_cast h.ne')).isQuotientMap

theorem rescale_eq (s t : ℝ) : rescale θ z s = rescale θ z t ↔ circleCover s = circleCover t := by
  change param θ z _ = param θ z _ ↔ _
  rw [kernel,eq_comm (a := circleCover s),circleCover_eq_iff]
  exact exists_congr fun m ↦ by
    rw [← mul_add,mul_right_inj' (by exact_mod_cast h.ne' : (period θ z : ℝ) ≠ 0)]

def turn : C(ℝ,Circle) := ⟨circleCover,circleCover_covering.continuous⟩

def finiteModel (h : 0 < period θ z) : Circle ≃ₜ Leaf θ z :=
  ((IsQuotientMap.homeomorph (f := turn)
    (circleCover_covering.isQuotientMap circleCover_surjective)).symm.trans
      (Homeomorph.Quotient.congrRight (r' := Setoid.ker ⇑(rescale θ z)) fun a b ↦ (rescale_eq h a b).symm)).trans
        (rescale_quotient h).homeomorph

theorem finiteModel_apply (s : ℝ) : finiteModel h (circleCover s) = rescale θ z s := by
  let e := IsQuotientMap.homeomorph (f := turn)
    (circleCover_covering.isQuotientMap circleCover_surjective)
  have he : e.symm (circleCover s) = Quotient.mk (Setoid.ker ⇑turn) s :=
    e.symm_apply_apply (Quotient.mk _ s)
  unfold finiteModel
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,he]
  rfl

theorem finiteModel_over (x : Circle) :
    restriction θ z (finiteModel h x) = x ^ period θ z := by
  obtain ⟨s,rfl⟩ := circleCover_surjective x
  rw [finiteModel_apply]
  exact (param_over θ z _).trans (circleCover_mul_nat _ _)

end ANNS.AlgebraicTopology.CircleSuspension
