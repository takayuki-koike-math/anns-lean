module

public import ANNSUeda.Suspension.NormalCharacter
public import ANNS.ChapterII.ContinuousAtlasFlat

/-! # ANNS IV.7. The continuous frame on the strip and the dual frame convention. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open ANNS.CousinData

def gauge (z : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp ((z.im / S.τ.im : ℝ) * Complex.log S.μ)) (Complex.exp_ne_zero _)

theorem gauge_continuous : Continuous S.gauge := by
  apply Units.continuous_iff.mpr
  have h : Continuous fun z : ℂ => Complex.exp ((z.im / S.τ.im : ℝ) * Complex.log S.μ) := by
    fun_prop
  exact ⟨h,by simp only [Units.val_inv_eq_inv_val]; exact h.inv₀ (fun z => Complex.exp_ne_zero _)⟩

theorem gauge_factor (h : S.Related p q) :
    (S.gauge p.1 : ℂ) * S.factor p q = (S.gauge q.1 : ℂ) := by
  have hi : (p.1.im / S.τ.im : ℝ) + (S.index p q : ℝ) = q.1.im / S.τ.im := by
    rw [eq_div_iff S.upper.ne',add_mul,div_mul_cancel₀ _ S.upper.ne',S.index_value h]
    ring
  have he : ((p.1.im / S.τ.im : ℝ) : ℂ) + (S.index p q : ℂ) =
      ((q.1.im / S.τ.im : ℝ) : ℂ) := by exact_mod_cast hi
  have hm : S.factor p q = Complex.exp ((S.index p q : ℂ) * Complex.log S.μ) := by
    rw [Complex.exp_intCast_mul,Complex.exp_log (show S.μ ≠ 0 from S.germ.nonzero)]
    rfl
  simp only [gauge,Units.val_mk0,hm,← Complex.exp_add,← add_mul,he]

def patch (a : ℂ) : Set S.center := Subtype.val ⁻¹' (S.chart a).source

def localGauge (a : ℂ) (x : S.center) := S.gauge (S.chart a x.val).1

theorem gauge_on (a : ℂ) : ContinuousOn (S.localGauge a) (S.patch a) :=
  S.gauge_continuous.comp_continuousOn
    (((S.chart a).continuousOn.comp continuous_subtypeVal.continuousOn
      (show MapsTo Subtype.val (S.patch a) (S.chart a).source from fun _ h => h)).fst)

/-- The derivative cocycle in fibre coordinates. Its dual on frames is
the actual normal frame cocycle of the conormal presentation. -/
def normalCoordinates : Cocycle ℂ S.center ℂˣ where
  U := S.patch
  isOpen_U a := (S.chart a).open_source.preimage continuous_subtypeVal
  cover x := S.chart_cover x.val
  transition a b x := (S.localGauge a x)⁻¹ * S.localGauge b x
  continuousOn_transition a b :=
    ((S.gauge_on a).mono inter_subset_left).inv.mul ((S.gauge_on b).mono inter_subset_right)
  cocycle a b c x _ _ _ := by group

theorem normal_derivative {a b : ℂ} {x : S.center} (ha : x ∈ S.patch a)
    (hb : x ∈ S.patch b) :
    (S.normalCoordinates.transition a b x : ℂ) =
      deriv (S.change (S.chart b x.val) (S.chart a x.val)) 0 := by
  rw [S.change_deriv (S.chart_related ha hb)]
  change ((S.localGauge a x)⁻¹ * S.localGauge b x : ℂˣ).val = _
  rw [Units.val_mul,Units.val_inv_eq_inv_val]
  unfold localGauge
  rw [← S.gauge_factor (S.chart_related ha hb),inv_mul_cancel_left₀ (Units.ne_zero _)]

end Data

end
end ANNS.ChapterIV.Suspension
