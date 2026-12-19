module

public import ANNS.ChapterIII.FrameDomination
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # ANNS III.2.103. Complex-valued real alternating maps in the paired exterior basis -/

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

def pairedBasis (n : ℕ) : Module.Basis (Fin (n*2)) ℝ (H n) :=
  (Pi.basisFun ℝ _).map (ComplexGeometry.Atlas.Paired.join n).toLinearEquiv

theorem pairedBasis_apply (i : Fin (n*2)) : pairedBasis n i = paired n i := rfl

theorem eval_coord (i : Fin (n*2)) (v : H n) :
    evalOne v (letters n i) = ((pairedBasis n).coord i v : ℂ) := by
  have he : evalReal (letters n i) = Complex.ofRealCLM.toLinearMap.comp ((pairedBasis n).coord i) := by
    apply (pairedBasis n).ext
    intro j
    change evalOne (paired n j) (letters n i) = ((pairedBasis n).coord i (pairedBasis n j) : ℂ)
    have ht := congrArg (fun M ↦ M j i) (eval_matrix n)
    simpa [Module.Basis.coord_apply,Finsupp.single_apply,apply_ite Complex.ofReal,Matrix.one_apply,eq_comm] using ht
  exact LinearMap.congr_fun he v

abbrev RealIndex (n d : ℕ) := Set.powersetCard (Fin (n*2)) d

def subtuple (s : RealIndex n d) := Set.powersetCard.ofFinEmbEquiv.symm s

def realWord (s : RealIndex n d) : Alg n :=
  ιMulti ℂ d (letters n ∘ subtuple s)

theorem word_coord (s : RealIndex n d) (v : Fin d → H n) :
    evaluate v (realWord s) =
      (((pairedBasis n).exteriorPower d).repr (exteriorPower.ιMulti ℝ d v) s : ℂ) := by
  rw [exteriorPower.basis_repr_apply,exteriorPower.ιMultiDual_apply_ιMulti,
    realWord,evaluate_det,← Complex.ofRealHom_eq_coe,RingHom.map_det]
  congr 1
  ext i j
  exact eval_coord _ _

end ANNS.ChapterIII.Bidegree.Frame
