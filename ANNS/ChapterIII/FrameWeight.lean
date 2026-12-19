module

public import ANNS.ChapterIII.FrameDomination
public import ANNS.ChapterIII.FrameTestComplex

/-! # ANNS III.2.100. Evaluation on a complex p-plane, continuity and trace density -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

def sample (L : H p →L[ℂ] H n) : Alg n →ₗ[ℂ] ℂ :=
  evaluate (fun i ↦ L (paired p i))

theorem sample_apply (L : H p →L[ℂ] H n) (w : Alg n) :
    sample L w = realize (p*2) w (fun i ↦ L (paired p i)) := (realize_apply _ _).symm

theorem sample_continuous (w : Alg n) :
    Continuous (fun L : H p →L[ℂ] H n ↦ sample L w) := by
  simp_rw [sample_apply]
  exact (realize (p*2) w).cont.comp (continuous_pi fun i ↦
    continuous_id.clm_apply (continuous_const (y := paired p i)))

theorem J_continuous : Continuous (J (p := p) (n := n)) := by
  have he : J (p := p) (n := n) = fun L ↦ (sample L (traceForm p n)).re := by
    funext L
    rw [sample_apply,trace_value,ofReal_re]
  rw [he]
  exact Complex.continuous_re.comp (sample_continuous _)

theorem sample_bound (p : ℕ) (w : Alg n) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ L : H p →L[ℂ] H n, ‖sample L w‖ ≤ C * J L :=
  by simpa only [sample_apply] using bound p w

theorem sample_zero (L : H p →L[ℂ] H n) (hz : J L = 0) (w : Alg n) : sample L w = 0 := by
  obtain ⟨_,_,h⟩ := sample_bound p w
  exact norm_le_zero_iff.mp (by simpa [hz] using h L)

end ANNS.ChapterIII.Bidegree.Frame
