module

public import ANNS.ChapterIII.NadelDecreasingCurrent
public import ANNS.ChapterIII.NadelLogPole

/-! # ANNS III.2.134. The local weight with pole and square represents a current at least the identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open Plurisubharmonic.PotentialCurrent
open Function

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}



def modelWeight (u : H n → WithBot ℝ) (t : ℝ) : H n → ℝ :=
  realValue (logAddition u t) + Strict.square

theorem modelWeight_data [NeZero n] (hu : Psh Ω u) (hc : IsPreconnected (Ω : Set (H n)))
    (hne : ∃ x ∈ Ω,u x ≠ ⊥) {t : ℝ} (ht : 0 < t) :
    LocallyIntegrableOn (modelWeight u t) Ω volume ∧
    DominatesTrace Ω (modelWeight u t) (fun v ↦ (OneOne.h (1:Mat n) v v).re) ∧
    ∃ w,RepOn Ω (modelWeight u t) w := by
  have hp := logAddition_psh hu ht
  have ha : ∀ᵐ x ∂MeasureTheory.volume.restrict (Ω : Set (H n)),logAddition u t x ≠ ⊥ := by
    filter_upwards [logAddition_ae hu hc hne t] with x hx
    rw [hx]
    exact WithBot.coe_ne_bot
  have hi : LocallyIntegrableOn (realValue (logAddition u t)) Ω volume := by
    intro x hx
    obtain ⟨W,hw,_,_,hw'⟩ := hp.local_ball MeasureTheory.volume Ω.isOpen hx
      (dense_finite Ω.isOpen ha hx)
    exact ⟨W,mem_nhdsWithin_of_mem_nhds hw,hw'⟩
  have hl : LocallyIntegrableOn (modelWeight u t) Ω volume :=
    hi.add ((Strict.smooth_square (n := n)).continuous.continuousOn.locallyIntegrableOn
      Ω.isOpen.measurableSet)
  have hb := square_bound hi (weak_of_psh hi hp (by
    filter_upwards [ha] with y hy
    obtain ⟨a,he⟩ := WithBot.ne_bot_iff_exists.mp hy
    simp only [Plane.ofReal,realValue,← he,WithBot.unbotD_coe]))
  exact ⟨hl,hb,(weak_iff hl).mp (hb.nonnegative fun v ↦
    (Complex.le_def.mp (h_semidef Matrix.PosSemidef.one v)).1)⟩

end ANNS.ChapterIII.Plurisubharmonic.Representation
