module

public import ANNS.ChapterI.ComplexTorusCoordinates

/-! # Actual complex Euclidean formula for periodic convolution

The formula is transported by a volume-preserving real linear equivalence,
so it is the Lebesgue convolution on complex n-space, with no Jacobian or
measure-normalization assumption. The kernel is the pullback of the real
normalized smooth kernel.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.ComplexTorus

def kernel (n k : ℕ) (x : WeakWirtinger.Space n) : ℝ :=
  ConcreteMollifiers.kernel (Fin (2*n) → ℝ) volume k (coordinates n x)

theorem kernel_smooth (n k : ℕ) : ContDiff ℝ ∞ (kernel n k) :=
  (ConcreteMollifiers.smooth (Fin (2*n) → ℝ) volume k).comp (coordinates n).contDiff

theorem kernel_nonneg (n k : ℕ) (x : WeakWirtinger.Space n) : 0 ≤ kernel n k x :=
  ConcreteMollifiers.nonneg (Fin (2*n) → ℝ) volume k _

theorem kernel_mass (n k : ℕ) : ∫ x,kernel n k x=1 := by
  change (∫ x,ConcreteMollifiers.kernel (Fin (2*n) → ℝ) volume k (coordinates n x))=1
  rw [(coordinates_measurePreserving n).integral_comp
    (coordinates n).toHomeomorph.measurableEmbedding]
  exact ConcreteMollifiers.mass (Fin (2*n) → ℝ) volume k

theorem convolution_formula {n : ℕ} (θ : (Fin (2*n) → ℝ) → ℝ)
    (f : TorusL2.Torus (2*n) → ℂ) (x : WeakWirtinger.Space n) :
    TorusL2.convolution θ f (quotient n x)=
      ∫ y,θ (coordinates n y) • lift f (x-y) := by
  have h := (coordinates_measurePreserving n).integral_comp
    (coordinates n).toHomeomorph.measurableEmbedding
    (fun y ↦ θ y • f (quotient n x-TorusL2.quotientMap (2*n) y))
  change _=∫ y,θ (coordinates n y) • f (quotient n (x-y))
  simpa only [map_sub,quotient_apply,TorusL2.convolution] using h.symm

theorem smoothSequence_formula (n : ℕ) (u : TorusL2.Space (2*n)) (k : ℕ)
    (x : WeakWirtinger.Space n) :
    lift (TorusL2.smoothSequence (2*n) u k) x=∫ y,kernel n k y • lift (u : _ → ℂ) (x-y) :=
  convolution_formula _ _ _

end ANNS.ComplexTorus
