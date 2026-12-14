module

public import ANNS.ChapterI.HodgeDagger
public import ANNS.ChapterI.HodgeCanonical

/-! # Matrix realization for a first-order operator with a variable connection term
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

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials

open scoped ComplexConjugate
variable {n r s q m l : ℕ} {U K : Set (Chart n)} {x : Chart n}

namespace System

variable {P : System n r s m} {Q : System n s q l} {v w : Chart n → Fiber r}


abbrev Map (r s : ℕ) := Fiber r →L[ℂ] Fiber s

variable (Y : Chart n → Map r s) (L : Fin n → Map r s)

def first : System n r s 1 where
  part a b := .plus
    (.lower Nat.zero_lt_one (.coeff (fun y ↦ Y y (Pi.basisFun ℂ (Fin r) b) a)))
    (.total fun i ↦ .comp (.coeff (fun _ ↦ L i (Pi.basisFun ℂ (Fin r) b) a)) (.dir i))

theorem first_smooth (h : ∀ v,ContDiffOn ℝ ∞ (fun y ↦ Y y v) U) :
    (first Y L).Smooth U := fun a b ↦
  ⟨contDiffOn_pi.mp (h (Pi.basisFun ℂ (Fin r) b)) a,fun _ ↦ ⟨contDiffOn_const,trivial⟩⟩

theorem linear_components (K : Map r s) (u : Fiber r) (a : Fin s) :
    (∑ b,K (Pi.basisFun ℂ (Fin r) b) a * u b) = K u a := by
  refine Eq.trans ?_ (congrFun (frame_expansion K.toLinearMap u) a).symm
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem first_act (hv : DifferentiableAt ℝ v x) :
    (first Y L).act v x = Y x (v x) + ∑ i,L i (fderiv ℝ v x (Pi.basisFun ℝ (Fin n) i)) := by
  funext a
  simp only [act,first,Op.act,Finset.sum_add_distrib,Pi.add_apply,Finset.sum_apply]
  rw [linear_components,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← linear_components]
  apply Finset.sum_congr rfl
  intro b _
  have he := ((ContinuousLinearMap.proj b : Fiber r →L[ℝ] ℂ).hasFDerivAt.comp x
    hv.hasFDerivAt).fderiv
  exact congrArg (L i _ a * ·)
    (congrArg (fun K ↦ K (Pi.basisFun ℝ (Fin n) i)) he)

theorem first_principal (y ξ : Chart n) (u : Fiber r) :
    (first Y L).principal y ξ u = ∑ i,ξ i • L i u := by
  funext a
  simp only [principal,first,Op.principal,zero_add,Finset.sum_mul,Finset.sum_apply,
    Pi.smul_apply,Complex.real_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← linear_components,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

end System

end ANNS.Hodge
