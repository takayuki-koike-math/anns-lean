module

public import ANNSUedaBridge.CylinderInverse

/-! # ANNS III.3.12. The Neumann recursion in the horizontal Wiener algebra. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
variable {W V : ℝ → ℝ} {ι : Type*} {P Q : ι → ℂ → ℂ}


/-- The prescribed equation is (1 + G) ∂̄H = F (1 + ∂H).
Use a fixed numerical geometric majorant for all periods. -/
def charges (M : ℝ) (i : ℕ) := M * (1/2:ℝ)^i

theorem charges_sum (M : ℝ) : HasSum (charges M) (2*M) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left M
  convert h using 1
  · rfl
  ring

theorem charges_step (d : Source A M F) (e : Source A M G) (hm : M ≤ 1/8)
    {n : ℕ} {U V : ℂ → ℂ} (hu : Source A (charges M n) U)
    (hv : BoundedWaves A (3 * charges M n) V) :
    Source A (charges M (n+1)) (F*V + -(G*U)) := by
  apply ((d.mul hv).add (e.mul (hu.unweight envelope_le)).neg).weaken
  have h : 0 ≤ charges M n := hu.nonneg
  rw [show charges M (n+1) = charges M n / 2 by unfold charges; ring]
  linarith only [mul_le_mul_of_nonneg_right hm h]

theorem responses (hA : 0 < A) (d : Source A M F) (e : Source A M G) (hm : M ≤ 1/8) :
    ∃ P Q R : ℕ → ℂ → ℂ, (∀ n, Response A (charges M n) (P n) (Q n) (R n)) ∧
      P 0 = F ∧ ∀ n, P (n+1) = F*Q n + -(G*P n) := by
  let E (n : ℕ) := {p : ℂ → ℂ // Source A (charges M n) p}
  have ht : ∀ (n : ℕ) (p : E n), ∃ q r : ℂ → ℂ, BoundedWaves A (3*charges M n) q ∧
      Response A (charges M n) p.val q r := fun _ p => source_inverse hA p.property
  choose q r hq hr using ht
  let step (n : ℕ) (p : E n) : E (n+1) :=
    ⟨_,charges_step d e hm p.property (hq n p)⟩
  let p : (n : ℕ) → E n := Nat.rec (motive := E)
    (⟨F,by simpa [charges] using d⟩ : E 0) step
  exact ⟨fun n => (p n).val,fun n => q n (p n),fun n => r n (p n),
    fun n => hr n (p n),rfl,fun _ => rfl⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
