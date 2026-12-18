module

public import ANNS.ChapterIII.NormalCoordinate
public import Oka.FiniteAlgebra

/-! # ANNS III.2.62. Coordinate primes, their distinctness, and their point orders -/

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

open Hardy
open scoped Weierstrass

variable {P Q : FormalMultilinearSeries ℂ (W ι) ℂ} {f g : W ι → ℂ} {j : ι}

theorem axis_nonunit (j : ι) : ¬ IsUnit (axis j) := by
  rw [isUnit_iff_value_ne_zero,axis,value_ofFun]
  simp [param]

theorem axis_order (j : ι) : pointOrder (axis j) = 1 := by
  apply le_antisymm
  · have h : radial (axis j) (vector j) = ↑(1 : ℕ) :=
      radial_homogeneous (param_analytic j) (fun t v ↦ by simp [param]) (by simp [param,vector])
    exact (pointOrder_le_radial (axis j) _).trans_eq (h.trans Nat.cast_one)
  rw [Order.one_le_iff_pos,pos_iff_ne_zero,ne_eq,pointOrder_zero]
  exact axis_nonunit j

theorem axis_ne (j : ι) : axis j ≠ 0 := by
  intro h
  have he := axis_order j
  rw [h,pointOrder,order_zero] at he
  exact ENat.one_ne_top he.symm

def projection (j : ι) : HolGerm (W ι) →+* HolGerm (W ι) :=
  Oka.Third.baseChange (reset j) (reset_zero j) (reset_analytic j)

theorem proj_iff (u : HolGerm (W ι)) :
    axis j ∣ u ↔ projection j u = 0 := by
  have he : projection j u = ofFun (u.representative ∘ reset j)
      (u.representative_analytic.comp_of_eq (reset_analytic j) (reset_zero j)) := by
    change Oka.germAt _ _ (u.representative_analytic.comp_of_eq (reset_analytic j) (reset_zero j)) = _
    rw [Oka.germAt_zero_center]
  rw [he,← germ_eq u]
  rw [axis_divides]
  have hz : ofFun u.representative u.representative_analytic = u := germ_eq u
  simp only [hz]
  constructor
  · intro h
    have hc : Tendsto (reset j) (𝓝 (0 : W ι)) (𝓝 0) := by
      simpa only [reset_zero] using (reset_analytic j).continuousAt.tendsto
    exact Subtype.ext (Germ.coe_eq.mpr ((hc.eventually h).mono fun v hv ↦ hv (reset_apply j v)))
  intro h
  have hx : u.representative ∘ reset j =ᶠ[𝓝 0] (fun _ ↦ (0 : ℂ)) :=
    Germ.coe_eq.mp (congrArg Subtype.val h)
  exact hx.mono fun v hv h₀ ↦ by simpa only [Function.comp_apply,reset,param,h₀,zero_smul,sub_zero] using hv

theorem axis_prime (j : ι) : Prime (axis j) := by
  refine ⟨axis_ne j,axis_nonunit j,fun a b ↦ ?_⟩
  rw [proj_iff,proj_iff,proj_iff,map_mul,mul_eq_zero]
  exact id

theorem distinct {i j : ι} (h : i ≠ j) : ¬ axis i ∣ axis j := by
  rw [proj_iff]
  have hp : projection i (axis j) = axis j := by
    have hc := (reset_analytic i).continuousAt.tendsto
    rw [reset_zero] at hc
    apply Subtype.ext
    change (Oka.germAt _ _ ((axis j).representative_analytic.comp_of_eq
      (reset_analytic i) (reset_zero i))).val = _
    rw [Oka.germAt_zero_center]
    have he : (axis j).representative =ᶠ[𝓝 0] param j := Germ.coe_eq.mp (representative_germ _)
    exact Germ.coe_eq.mpr ((hc.eventually he).mono fun v hv ↦ by
      change (axis j).representative (reset i v) = param j v
      rw [hv]
      simp [reset,param,vector,Ne.symm h])
  rw [hp]
  exact axis_ne j

end ANNS.ChapterIII.VanishingOrder
