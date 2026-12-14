module

public import ANNS.ChapterI.WirtingerSobolev
public import ANNS.ChapterI.TorusSmoothApproximation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # I.8.38: complex Euclidean coordinates for the product torus

The real and imaginary coordinate basis gives a volume-preserving linear
equivalence from complex n-space to real 2n-space. Periodic torus lifts and
their smooth convolutions therefore have actual complex Euclidean lifts.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.ComplexTorus

def indexEquiv (n : ℕ) : ((_j : Fin n) × Fin 2) ≃ Fin (2*n) :=
  Fintype.equivOfCardEq (by simp [Nat.mul_comm])

def realBasis (n : ℕ) : OrthonormalBasis (Fin (2*n)) ℝ (WeakWirtinger.Space n) :=
  (WirtingerSobolev.realBasis n).reindex (indexEquiv n)

def coordinates (n : ℕ) : WeakWirtinger.Space n ≃L[ℝ] (Fin (2*n) → ℝ) :=
  (realBasis n).repr.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin (2*n)) ℝ)

theorem coordinates_measurePreserving (n : ℕ) :
    MeasurePreserving (coordinates n) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin (2*n))).comp (realBasis n).measurePreserving_repr

theorem coordinates_symm_measurePreserving (n : ℕ) :
    MeasurePreserving (coordinates n).symm volume volume :=
  (realBasis n).measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin (2*n)))

def quotient (n : ℕ) : WeakWirtinger.Space n →+ TorusL2.Torus (2*n) :=
  (TorusL2.quotientHom (2*n)).comp (coordinates n).toLinearEquiv.toAddMonoidHom

theorem quotient_apply (n : ℕ) (x : WeakWirtinger.Space n) :
    quotient n x=TorusL2.quotientMap (2*n) (coordinates n x) := rfl

theorem quotient_continuous (n : ℕ) : Continuous (quotient n) :=
  (TorusL2.quotientMap_continuous (2*n)).comp (coordinates n).continuous

theorem quotient_surjective (n : ℕ) : Surjective (quotient n) :=
  (TorusL2.quotient_surjective (2*n)).comp (coordinates n).surjective

def lift {n : ℕ} (f : TorusL2.Torus (2*n) → ℂ) : WeakWirtinger.Space n → ℂ := f ∘ quotient n

theorem smoothSequence_lift (n : ℕ) (u : TorusL2.Space (2*n)) (k : ℕ) :
    ContDiff ℝ ∞ (lift (TorusL2.smoothSequence (2*n) u k)) :=
  (TorusL2.smoothSequence_lift (2*n) u k).comp (coordinates n).contDiff

end ANNS.ComplexTorus
