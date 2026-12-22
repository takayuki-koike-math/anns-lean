module

public import ANNSUedaBridge.FatouTransport

/-! # ANNS III.3.16. The reciprocal model in (260) and its translation law. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {F G f g : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Fatou
variable {R r s : ℝ} {U V : Set ℂ} {φ ψ T Z Φ : ℂ → ℂ}

namespace Reciprocal

/-- The germ in (260). Division in Lean is total, so the domain on which
the formula is iterated will be specified explicitly. -/
def model (w : ℂ) := w / (1 - w)

def flip (w : ℂ) := -(w⁻¹)

def region (R : ℝ) := {w : ℂ | (w⁻¹).re < -R}

theorem involution (z : ℂ) : flip (flip z) = z := by simp [flip]

theorem image (R : ℝ) : flip '' Half R = region R := by
  ext w
  have h : flip w ∈ Half R ↔ w ∈ region R := by
    simp only [Half,flip,region,Set.mem_ofPred_eq,Complex.neg_re]
    constructor <;> intro e <;> linarith
  constructor
  · rintro ⟨z,hz,rfl⟩
    apply h.mp
    rwa [involution]
  exact fun t => ⟨flip w,h.mpr t,involution w⟩

theorem flip_ne (hz : z ≠ 0) : flip z ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)

theorem flip_analytic (hz : z ≠ 0) : AnalyticAt ℂ flip z := (analyticAt_id.inv hz).neg

theorem chart (hR : 0 < R) : Chart R flip flip := by
  refine ⟨fun _ hz => flip_analytic (half_ne hR.le hz),
    fun _ hz => flip_analytic (flip_ne (half_ne hR.le hz)),
    fun z _ => involution z,fun _ hz => flip_ne (half_ne hR.le hz),?_⟩
  simpa only [Function.comp_def,id_eq,neg_zero] using! (tendsto_inv₀_cobounded.comp right_inf).neg

theorem reciprocal (hw : w ≠ 0) : (model w)⁻¹ = w⁻¹ - 1 := by
  rw [model,inv_div,sub_div,one_div,div_self hw]

theorem advance : Advances (fun z => z+1) R := by
  intro z _
  rw [Complex.add_re,Complex.one_re]
  linarith

theorem intertwine (hR : 0 < R) (hz : z ∈ Half R) :
    model (flip z) = flip (z+1) := by
  have h : flip (model (flip z)) = z+1 := by
    change -((model (flip z))⁻¹) = z+1
    rw [reciprocal (flip_ne (half_ne hR.le hz)),neg_sub]
    simp [flip,add_comm,sub_eq_add_neg]
  rw [← h,involution]

end Reciprocal
end Fatou
end
end ANNS.ChapterIII.Dynamics
