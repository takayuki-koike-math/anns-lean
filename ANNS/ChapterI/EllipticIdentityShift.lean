module

public import ANNS.ChapterI.EllipticForcedWindow

/-! # The identity shift preserves ellipticity in every positive order
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n} {U K : Set (Chart n)}


open scoped Classical

def constantJet (n m : ℕ) : JetIndex n m := ⟨0,zeroIndex n⟩

def addIdentity (A : Coefficients n r m) : Coefficients n r m :=
  fun z y ↦ Matrix.of fun a b ↦ A z y a b + if z = constantJet n m ∧ b = a then 1 else 0

theorem SmoothCoefficients.addIdentity (h : SmoothCoefficients U A) :
    SmoothCoefficients U (EllipticLocal.addIdentity A) :=
  fun z a b ↦ (h z a b).add contDiffOn_const

theorem addIdentity_symbol (hm : 0 < m) (ξ : Fin n → ℂ) :
    symbol (addIdentity A) x ξ = symbol A x ξ := by
  have hn (a : MultiIndex n m) :
      (⟨Fin.last m,a⟩ : JetIndex n m) ≠ constantJet n m := by
    intro he
    exact hm.ne' (congrArg (fun z : JetIndex n m ↦ z.1.val) he)
  ext v a
  simp [symbol_apply,addIdentity,hn]

theorem EllipticAt.addIdentity (hm : 0 < m) (h : EllipticAt A x) :
    EllipticAt (EllipticLocal.addIdentity A) x := by
  intro ξ hξ
  rw [addIdentity_symbol hm]
  exact h ξ hξ

theorem addIdentity_apply (A : Coefficients n r m) (v : Chart n → Fiber r) (x : Chart n) :
    applyOperator (addIdentity A) v x = applyOperator A v x + v x := by
  funext a
  simp only [applyOperator,addIdentity,Matrix.of_apply,add_mul,Finset.sum_add_distrib,Pi.add_apply]
  congr 1
  rw [Finset.sum_eq_single (constantJet n m)]
  · have hz : canonicalWord (zeroIndex n) = [] := List.eq_nil_of_length_eq_zero (canonicalWord_length _)
    simp [constantJet,coordinatePartial,hz,word]
  · intro z _ hz
    simp [hz]
  · simp

end ANNS.EllipticLocal
