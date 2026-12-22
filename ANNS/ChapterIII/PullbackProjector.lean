module

public import ANNS.ChapterIII.SmoothExteriorPull
public import ANNS.ChapterIII.BidegreeProjector

/-! # ANNS III.2.131. Projection to bidegree commutes with pullback on a homogeneous form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {m : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m} {G : H m → H n}

theorem Substitution.pick_pull (h : Substitution F U V) {k : ℕ} {v : WithFrame.Local V}
    (hv : v ∈ WithFrame.Connection.totalDegree V k) (p q : ℕ) :
    pick p q (h.pullForm v) = h.pullForm (pick p q v) := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l,r,_,hz⟩ := hw
    by_cases e : (p,q) = (l,r)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [pick_self (h.pullForm_type hz),pick_self hz]
    rw [pick_other e (h.pullForm_type hz),pick_other e hz,map_zero]
  | zero => simp only [map_zero]
  | add _ _ _ _ hy hz => simp only [map_add,hy,hz]
  | smul c _ _ hw => simp only [map_smul,hw]

end ANNS.ChapterIII.Bidegree
