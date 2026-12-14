module

public import ANNS.ChapterI.HodgeExpression
public import ANNS.ChapterI.HodgePairing

/-! # Rectangular systems on the local coefficient frames of adjacent form bundles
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


structure System (n r s m : ℕ) where
  part : Fin s → Fin r → Op n m

namespace System

variable {P : System n r s m} {Q : System n s q l} {v w : Chart n → Fiber r}


def Smooth (U : Set (Chart n)) (P : System n r s m) : Prop :=
  ∀ a b,(P.part a b).Smooth U

def act (P : System n r s m) (v : Chart n → Fiber r) (y : Chart n) (a : Fin s) :=
  ∑ b,(P.part a b).act (fun z ↦ v z b) y

def principal (P : System n r s m) (y ξ : Chart n) (u : Fiber r) (a : Fin s) :=
  ∑ b,(P.part a b).principal y ξ * u b

def plus (P R : System n r s m) : System n r s m :=
  ⟨fun a b ↦ (P.part a b).plus (R.part a b)⟩

def comp (Q : System n s q l) (P : System n r s m) : System n r q (m+l) :=
  ⟨fun a b ↦ .total fun i ↦ (Q.part a i).comp (P.part i b)⟩

def adj (P : System n r s m) : System n s r m :=
  ⟨fun a b ↦ (P.part b a).adj⟩

theorem smooth_act (hU : IsOpen U) (h : P.Smooth U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (P.act v) U :=
  contDiffOn_pi.mpr fun a ↦ ContDiffOn.sum fun b _ ↦ Op.smooth hU (h a b) (contDiffOn_pi.mp hv b)

theorem locality (P : System n r s m) (hU : IsOpen U) (he : EqOn v w U) :
    EqOn (P.act v) (P.act w) U :=
  fun _ hy ↦ funext fun a ↦ Finset.sum_congr rfl fun b _ ↦
    Op.locality hU (P.part a b) (f := fun z ↦ v z b) (g := fun z ↦ w z b)
      (fun _ hz ↦ congrFun (he hz) b) hy

theorem act_zero (P : System n r s m) : P.act 0 = 0 := by
  funext y a
  unfold act
  exact Finset.sum_eq_zero fun b _ ↦ congrFun (P.part a b).act_zero y

theorem support (P : System n r s m) (v : Chart n → Fiber r) :
    tsupport (P.act v) ⊆ tsupport v := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  apply hy
  have ht : EqOn v 0 (tsupport v)ᶜ := fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
  exact (P.locality (isClosed_tsupport _).isOpen_compl ht hn).trans (congrFun P.act_zero y)

theorem act_add (hU : IsOpen U) (h : P.Smooth U)
    (hv : ContDiffOn ℝ ∞ v U) (hw : ContDiffOn ℝ ∞ w U) :
    EqOn (P.act (v+w)) (P.act v + P.act w) U := by
  intro y hy
  funext a
  simp only [act,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦
    Op.act_add hU (h a b) (contDiffOn_pi.mp hv b) (contDiffOn_pi.mp hw b) hy

theorem act_smul (hU : IsOpen U) (h : P.Smooth U)
    (hv : ContDiffOn ℝ ∞ v U) (c : ℂ) :
    EqOn (P.act (c • v)) (c • P.act v) U := by
  intro y hy
  funext a
  simp only [act,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ Op.act_smul hU (h a b) (contDiffOn_pi.mp hv b) c hy

theorem Smooth.plus {R : System n r s m} (h : P.Smooth U) (h' : R.Smooth U) :
    (P.plus R).Smooth U := fun a b ↦ ⟨h a b,h' a b⟩

theorem Smooth.comp (h' : Q.Smooth U) (h : P.Smooth U) :
    (Q.comp P).Smooth U := fun a b i ↦ ⟨h' a i,h i b⟩

theorem Smooth.adj (h : P.Smooth U) : P.adj.Smooth U := fun a b ↦ Op.adj_smooth (h b a)

theorem plus_act (P R : System n r s m) (v : Chart n → Fiber r) :
    (P.plus R).act v = P.act v + R.act v := by
  funext y a
  simp only [plus,act,Op.act,Finset.sum_add_distrib,Pi.add_apply]

theorem comp_act (hU : IsOpen U) (h' : Q.Smooth U) (h : P.Smooth U)
    (hv : ContDiffOn ℝ ∞ v U) : EqOn ((Q.comp P).act v) (Q.act (P.act v)) U := by
  intro y hy
  funext a
  simp only [comp,act,Op.act]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Op.act_sum hU (h' a i)
    (fun b ↦ Op.smooth hU (h i b) (contDiffOn_pi.mp hv b)) Finset.univ hy).symm

theorem plus_principal (P R : System n r s m) (y ξ : Chart n) (v : Fiber r) :
    (P.plus R).principal y ξ v = P.principal y ξ v + R.principal y ξ v := by
  funext a
  simp only [plus,principal,Op.principal,add_mul,Finset.sum_add_distrib,Pi.add_apply]

theorem comp_principal (Q : System n s q l) (P : System n r s m) (y ξ : Chart n) (v : Fiber r) :
    (Q.comp P).principal y ξ v = Q.principal y ξ (P.principal y ξ v) := by
  funext a
  simp only [comp,principal,Op.principal,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end System

end ANNS.Hodge
