module

public import ANNS.ChapterIII.ConnectionPullback

/-! # ANNS III.2.19. The change of frame for a connection and its curvature. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

/-- If coefficients transform by u = g(F* v), compare the two matrices
after pullback. This version avoids choosing an inverse matrix. -/
def Gauge (h : Substitution F U V) (g Γ : Square U r) (Λ : Square V r) : Prop :=
  diff g + Γ*g = g*pullM h r Λ

variable {h : Substitution F U V} {g Γ : Square U r} {Λ : Square V r}

theorem Gauge.explicit (e : Gauge h g Γ Λ) {b : Square U r} (hb : b*g = 1) :
    pullM h r Λ = b*Γ*g + b*diff g := by
  rw [Matrix.mul_assoc,← Matrix.mul_add,add_comm (Γ*g),show diff g + Γ*g = _ from e,
    ← Matrix.mul_assoc,hb,one_mul]

theorem Gauge.operate (e : Gauge h g Γ Λ) (hg : Typed 0 0 g) (u : Column V r) :
    Connection.operate Γ (g *ᵥ pullC h r u) = g *ᵥ pullC h r (Connection.operate Λ u) := by
  rw [operate_apply,operate_apply,hg.diff_apply,map_add,pull_mulVec,pull_exterior,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← e,
    Matrix.add_mulVec]
  abel

theorem gauge_of_sections (hg : Typed 0 0 g)
    (he : ∀ i : Fin r, operate Γ (g *ᵥ pullC h r (Pi.single i 1)) =
      g *ᵥ pullC h r (operate Λ (Pi.single i 1))) : Gauge h g Γ Λ := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have e := he i
  rw [operate_apply,operate_apply,hg.diff_apply,map_add,pull_mulVec,pull_exterior,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,pull_single] at e
  rw [Matrix.add_mulVec]
  have e' := congrArg (fun v ↦ v - g *ᵥ pullC h r (exterior V r (Pi.single i 1))) e
  exact (by simpa only [add_right_comm,add_sub_cancel_right,add_sub_cancel_left] using e')

theorem Gauge.curvature (e : Gauge h g Γ Λ) (hg : Typed 0 0 g)
    (hΓ : IsOne Γ) (hΛ : IsOne Λ) :
    Connection.curvature Γ * g = g * pullM h r (Connection.curvature Λ) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have he := congrArg (Connection.operate Γ) (e.operate hg (Pi.single i 1))
  rw [formula_146 hΓ,e.operate hg,formula_146 hΛ,pull_mulVec,pull_single,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at he
  exact he

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
