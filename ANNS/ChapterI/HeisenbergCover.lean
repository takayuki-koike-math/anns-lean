module

public import ANNS.ChapterI.IntegerHeisenberg

/-! # A quotient covering with a noncommutative group
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace

namespace ANNS.AlgebraicTopology.Heisenberg

abbrev Base := Quotient (MulAction.orbitRel lattice Space)
def cover : Space → Base := Quotient.mk _

theorem small {x : ℝ} {a : ℤ} (h : dist (x+a) x < 1) : a = 0 := by
  rw [Real.dist_eq,add_sub_cancel_left,abs_lt] at h
  have l : -1 < a := by exact_mod_cast h.1
  have r : a < 1 := by exact_mod_cast h.2
  omega

theorem covering : IsQuotientCoveringMap cover lattice where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  toContinuousConstSMul := ⟨fun g ↦ g.val.continuous⟩
  apply_eq_iff_mem_orbit := Quotient.eq.trans MulAction.orbitRel_apply
  disjoint := by
    intro e
    refine ⟨Metric.ball e (1/2),Metric.ball_mem_nhds _ (by norm_num),?_⟩
    rintro g ⟨_,⟨u,hu,rfl⟩,hv⟩
    have hh : dist (g • u) u < 1 := by
      have h₁ := Metric.mem_ball.mp hu
      have h₂ := Metric.mem_ball.mp hv
      linarith [dist_triangle (g • u) e u, dist_comm u e]
    rcases g with ⟨_,a,b,c,rfl⟩
    change dist (shift a b c u) u < 1 at hh
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hh
    have ha := small (x := u.1) (a := a) hh.1
    have hb := small (x := u.2.1) (a := b) hh.2.1
    subst a b
    have hc : c = 0 := small (x := u.2.2) (by simpa [shift] using hh.2.2)
    subst c
    exact Subtype.ext shift_zero

def point := cover 0

def groupEquiv : Pi1 Base point ≃* lattice :=
  (covering.fundamentalGroupEquiv (x := point) ⟨0,rfl⟩).op.trans
    { toFun := fun x ↦ x.unop.unop
      invFun := fun g ↦ .op (.op g)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

open unitInterval

theorem lifted_class (γ : Path point point) (f : C(I,Space)) (g : lattice)
    (hf : cover ∘ f = γ) (h0 : f 0 = 0) (h1 : f 1 = g • (0 : Space)) :
    groupEquiv (loopClass γ) = g := by
  have h : covering.fundamentalGroupEquiv (x := point) ⟨0,rfl⟩
      (.of (.mk γ)) = .op g :=
    covering.fundamentalGroupToMulOpposite_apply_mk_eq hf h0 h1
  exact congrArg MulOpposite.unop h

end ANNS.AlgebraicTopology.Heisenberg
