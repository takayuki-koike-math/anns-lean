module

public import ANNS.ChapterI.HodgeSystems

/-! # Integration by parts for actual rectangular systems in the reference coordinate pairing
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


def dot (u v : Fiber r) := ∑ a,conj (u a) * v a

def CompactIn (U : Set (Chart n)) (v : Chart n → Fiber r) :=
  HasCompactSupport v ∧ tsupport v ⊆ U

theorem CompactIn.coord (h : CompactIn U v) (a : Fin r) :
    Op.TestIn U (fun y ↦ v y a) := by
  have hs : tsupport (fun y ↦ v y a) ⊆ tsupport v :=
    tsupport_comp_subset (g := fun z : Fiber r ↦ z a) rfl _
  exact ⟨h.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans h.2⟩

theorem CompactIn.apply (h : CompactIn U v) (P : System n r s m) : CompactIn U (P.act v) :=
  ⟨h.1.of_isClosed_subset (isClosed_tsupport _) (P.support _),(P.support _).trans h.2⟩

theorem dot_integral (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) (hw : ContDiffOn ℝ ∞ w U)
    (hs : CompactIn U v ∨ CompactIn U w) :
    (∫ y,dot (v y) (w y)) = ∑ a,testPair (fun y ↦ v y a) (fun y ↦ w y a) :=
  integral_finsetSum _ fun a _ ↦ Op.pair_integrable hU (contDiffOn_pi.mp hv a)
    (contDiffOn_pi.mp hw a) (hs.imp (·.coord a) (·.coord a))

theorem adj_pair (P : System n r s m) (hU : IsOpen U) (h : P.Smooth U)
    {u : Chart n → Fiber s} (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (hs : CompactIn U u ∨ CompactIn U v) :
    (∫ y,dot (u y) (P.act v y)) = ∫ y,dot (P.adj.act u y) (v y) := by
  rw [dot_integral hU hu (smooth_act hU h hv) (hs.imp id (·.apply P)),
    dot_integral hU (smooth_act hU h.adj hu) hv (hs.imp (·.apply P.adj) id)]
  have he (a) : testPair (fun y ↦ u y a) (fun y ↦ P.act v y a) =
      ∑ b,testPair (fun y ↦ u y a) ((P.part a b).act (fun z ↦ v z b)) := by
    simp only [act,testPair,Finset.mul_sum]
    exact integral_finsetSum _ fun b _ ↦ Op.pair_integrable hU (contDiffOn_pi.mp hu a)
      (Op.smooth hU (h a b) (contDiffOn_pi.mp hv b))
      (hs.imp (·.coord a) (fun t ↦ (t.coord b).act _))
  have he' (b) : testPair (fun y ↦ P.adj.act u y b) (fun y ↦ v y b) =
      ∑ a,testPair ((P.part a b).adj.act (fun z ↦ u z a)) (fun y ↦ v y b) := by
    simp only [adj,act,testPair,map_sum,Finset.sum_mul]
    exact integral_finsetSum _ fun a _ ↦ Op.pair_integrable hU
      (Op.smooth hU (Op.adj_smooth (h a b)) (contDiffOn_pi.mp hu a)) (contDiffOn_pi.mp hv b)
      (hs.imp (fun t ↦ (t.coord a).act _) (·.coord b))
  rw [Finset.sum_congr rfl (fun a _ ↦ he a),Finset.sum_congr rfl (fun b _ ↦ he' b),
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
    Op.adjoint hU (h a b) (contDiffOn_pi.mp hu a) (contDiffOn_pi.mp hv b)
      (hs.imp (·.coord a) (·.coord b))

theorem adj_symbol (P : System n r s m) (y ξ : Chart n) (u : Fiber s) (v : Fiber r) :
    dot (P.adj.principal y ξ u) v = (-1:ℂ)^m * dot u (P.principal y ξ v) := by
  simp only [dot,principal,adj,Op.adj_principal,map_sum,map_mul,map_pow,map_neg,map_one,
    starRingEnd_self_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end System

end ANNS.Hodge
