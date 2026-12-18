module

public import ANNS.ChapterIII.RadialCriterion
public import ANNS.ChapterIII.IdealOrder

/-! # ANNS III.2.61. Agreement with the one-variable order and the minimum over lines -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

open scoped Weierstrass

theorem le_pointOrder_iff [FiniteDimensional ℂ E] :
    (k : ℕ∞) ≤ pointOrder a ↔ ∀ v : E, (k : ℕ∞) ≤ radial a v := by
  rw [le_pointOrder,Weierstrass.maximal_eq_ker]
  exact mem_iff_radial

theorem pointOrder_le_radial [FiniteDimensional ℂ E] (a : HolGerm E) (v : E) :
    pointOrder a ≤ radial a v := by
  have h : pointOrder a = ⨅ w, radial a w :=
    ENat.eq_of_forall_natCast_le_iff fun _ ↦ by rw [le_pointOrder_iff,le_iInf_iff]
  rw [h]
  exact iInf_le _ v

theorem one_variable {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    pointOrder (ofFun f hf) = analyticOrderAt f 0 := by
  refine le_antisymm ?_ ?_
  · have h := pointOrder_le_radial (ofFun f hf) 1
    rw [radial_fun,show ray (1 : ℂ) = id from funext fun z ↦ mul_one z] at h
    exact h
  have h (k : ℕ) (hk : (k : ℕ∞) ≤ analyticOrderAt f 0) :
      (k : ℕ∞) ≤ pointOrder (ofFun f hf) := by
    obtain ⟨g,hg,he⟩ := (natCast_le_analyticOrderAt hf).mp hk
    rw [le_pointOrder,Weierstrass.maximal_eq_ker]
    let x := ofFun (id : ℂ → ℂ) (analyticAt_id (𝕜 := ℂ))
    have hx : x ∈ maximal ℂ := by change value x = 0; rfl
    have hfg : ofFun f hf = x ^ k * ofFun g hg := by
      apply Subtype.ext
      change (f : Germ (𝓝 (0 : ℂ)) ℂ) = ((id : ℂ → ℂ) : Germ (𝓝 (0 : ℂ)) ℂ) ^ k * _
      have hpow : ((id : ℂ → ℂ) : Germ (𝓝 (0 : ℂ)) ℂ) ^ k =
          ((id : ℂ → ℂ) ^ k : ℂ → ℂ) := by rw [Germ.coe_pow]
      rw [hpow]
      exact Germ.coe_eq.mpr (show f =ᶠ[𝓝 0] (id : ℂ → ℂ) ^ k * g by
        simpa only [EventuallyEq,Pi.mul_apply,Pi.pow_apply,id_eq,smul_eq_mul,sub_zero] using he)
    rw [hfg]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx k)
  exact le_of_eq_of_le (show analyticOrderAt f 0 = min (analyticOrderAt f 0) (pointOrder (ofFun f hf))
    from ENat.eq_of_forall_natCast_le_iff fun k ↦ by
      rw [le_min_iff];exact ⟨fun hk ↦ ⟨hk,h k hk⟩,And.left⟩) (min_le_right _ _)

end ANNS.ChapterIII.VanishingOrder
