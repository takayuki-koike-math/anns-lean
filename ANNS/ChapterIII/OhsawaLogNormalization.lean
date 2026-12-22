module

public import ANNS.ChapterIII.OhsawaStrictVanish

/-! # ANNS III.2.194 and 196. The additive constant in the regularized logarithmic exhaustion. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2630000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable (L : HolBundle.Object A 1) (h : L.data.Metric) (g : Fundamental.Metric b)
open ComplexGeometry.AnalyticGeometry.Exhaustion
open Plurisubharmonic.PotentialCurrent
variable (F : L.data.Frame U) {a : ℝ} {s : X → ℝ}
open Atlas Atlas.Pure OneOne
open ANNS.ChapterIII.Ohsawa.Hartogs (inside inside_smooth levi_inside)
open Fundamental.Metric (PshExhaustion)
local notation "𝒪ₚ" b:arg U:arg => Atlas.open_pure b U

theorem StrictEnd.shift_by (e : StrictEnd A ψ) (b : A.Pure n) (a : ℝ) :
    StrictEnd A (fun x => ψ x + a) := by
  have d := add_const_smooth e.smooth a
  obtain ⟨K,h,t⟩ := e.strict
  refine ⟨⟨d,psh_of_nonnegative (b := b) d ?_,?_⟩,K,h,?_⟩
  · intro y
    rw [levi_shift b e.smooth]
    exact levi_nonneg b e.smooth e.psh y
  · intro c
    simpa only [lt_sub_iff_add_lt] using e.compact (c-a)
  · intro x hx
    apply strict_of_positive (b := b) d
    rw [levi_shift b e.smooth]
    refine (Atlas.strict_hessian_at (b.admitted x) (b.mem x) ?_).mp (t x hx)
    exact (Atlas.realC_iff (b.admitted x) (b.mem x)).mpr
      (((Atlas.realC_iff (b.admitted x) (b.mem x)).mp (e.smooth x trivial)).of_le (by simp))

def normalizedLog (a t : ℝ) := rise a (-Real.log t) + -threshold a

theorem normalizedLog_lower (p : 0 < a) (w : a ≤ 1) (t : ℝ) :
    1 ≤ normalizedLog a t := by
  have i : 0 ≤ rise a (-Real.log t) := (le_max_left _ _).trans
    (kernel.max_le_regularized (0,-Real.log t + threshold a))
  have l := Real.log_nonpos (half_pos p).le (show a/2 ≤ 1 by linarith)
  rw [normalizedLog,threshold]
  linarith

theorem normalizedLog_near {t : ℝ} (p : 0 < t) (w : t < Real.exp (threshold a - 3)) :
    normalizedLog a t = -Real.log t := by
  rw [normalizedLog,← translate_upper a p,upper_small _ _ w,add_neg_cancel_right]

theorem normalizedLog_size (d : A.RealCOn ∞ s univ) (e : EqOn s (size L h F) U)
    (a : ℝ) (hx : x ∈ U) :
    normalizedLog a (s x) = -Real.log (size L (normalize L h a d) F x) + -threshold a := by
  have p := size_pos L h F hx
  have j : 0 < s x := (e hx).symm ▸ p
  rw [normalizedLog,← translate_upper a j,size_normalize,← e hx,
    Real.log_mul (Real.exp_pos _).ne' j.ne',Real.log_exp]
  ring

end ANNS.ChapterIII.Ohsawa
