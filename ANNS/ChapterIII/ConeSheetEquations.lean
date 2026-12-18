module

public import ANNS.ChapterIII.ConeSheet

/-! # ANNS III.2.68. Both inverse identities on a sheet of the quadratic quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

namespace Sheet

open Ramification.Square

variable (u : Data)

theorem left {w : H 2} (hw : w ∈ src u) : back u (Φ w) = w := by
  have he : root u (Φ w) = w u.i := by
    rw [root,square]
    exact u.branch.left hw
  have hn := u.avoids (w u.i) hw
  funext j
  unfold back
  rw [he]
  have hz : Φ w 2 = w 0 * w 1 := rfl
  rw [hz]
  by_cases h : j = u.i
  · rw [ite_eq_left h,h]
  rw [ite_eq_right h,div_eq_iff hn]
  generalize u.i = i at h ⊢
  fin_cases j <;> fin_cases i <;> first | exact absurd rfl h | rfl | exact mul_comm _ _

theorem right {z : H 3} (hz : z ∈ tgt u) (hc : z ∈ cone) :
    Φ (back u z) = z := by
  have hr := root_sq u hz
  have hn := root_ne u hz
  have he : z 0 * z 1 = z 2 ^ 2 := hc
  rcases show u.i = 0 ∨ u.i = 1 by omega with h|h
  · have hs : root u z ^ 2 = z 0 := by rw [h] at hr; exact hr
    have ht : (z 2 / root u z) ^ 2 = z 1 := by
      rw [div_pow,← he,← hs,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
    funext i
    fin_cases i <;> simp [Φ,back,h,hs,ht,mul_div_cancel₀ _ hn]
  have hs : root u z ^ 2 = z 1 := by rw [h] at hr; exact hr
  have ht : (z 2 / root u z) ^ 2 = z 0 := by
    rw [div_pow,← he,← hs,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  funext i
  fin_cases i <;> simp [Φ,back,h,hs,ht,div_mul_cancel₀ _ hn]

def front (w : src u) : tgt u := ⟨Φ w.val,into u w.property⟩
def inverse (z : tgt u) : src u := ⟨back u z.val,back_mem u z.property⟩

theorem left_inverse : Function.LeftInverse (inverse u) (front u) :=
  fun w ↦ Subtype.ext (left u w.property)

theorem image : Set.range (front u) = Subtype.val ⁻¹' cone := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact lands w.val
  exact fun h ↦ ⟨inverse u z,Subtype.ext (right u z.property h)⟩

end Sheet

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
