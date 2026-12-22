module

public import ANNS.ChapterIII.StarSquare

/-! # ANNS III.2.105. Checking adjoints on the ordered coframe basis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

def Adjoint (P Q : Module.End ℂ (Alg n)) : Prop :=
  ∀ v w,gram (P v) w = gram v (Q w)

variable {P Q R D : Module.End ℂ (Alg n)}

theorem adjoint_of_basis
    (h : ∀ S T : Idx n,gram (P (blade S)) (blade T) = gram (blade S) (Q (blade T))) :
    Adjoint P Q := by
  intro v w
  refine blades (fun t ↦ gram (P t) w = gram t (Q w))
    ?_ (by simp) ?_ ?_ v
  · intro S
    refine blades (fun t ↦ gram (P (blade S)) t = gram (blade S) (Q t))
      (h S) (by simp) ?_ ?_ w
    · intro a b ha hb
      rw [gram_add',map_add,gram_add',ha,hb]
    · intro z a ha
      rw [gram_smul',map_smul,gram_smul',ha]
  · intro a b ha hb
    rw [map_add,gram_add,ha,hb,gram_add]
  · intro z a ha
    rw [map_smul,gram_smul,ha,gram_smul]

theorem Adjoint.symm (hp : Adjoint P Q) : Adjoint Q P := by
  intro v w
  rw [gram_symm,← hp,← gram_symm]

theorem Adjoint.unique (hp : Adjoint P Q) (hr : Adjoint P R) : Q = R := by
  apply LinearMap.ext
  intro v
  exact gram_ext fun w ↦ (hp.symm v w).trans (hr.symm v w).symm

theorem Adjoint.mul (hp : Adjoint P Q) (hr : Adjoint R D) : Adjoint (P*R) (D*Q) :=
  fun v w ↦ (hp (R v) w).trans (hr v (Q w))

theorem Adjoint.smul (z : ℂ) (hp : Adjoint P Q) : Adjoint (z • P) (conj z • Q) := by
  intro v w
  rw [LinearMap.smul_apply,LinearMap.smul_apply,gram_smul,gram_smul',conj_conj,hp]

theorem gram_hodge (v w : Alg n) :
    gram (hodge n v) (hodge n w) = gram v w := by
  refine blades (fun t ↦ gram (hodge n t) (hodge n w) = gram t w)
    ?_ (by simp) ?_ ?_ v
  · intro S
    refine blades (fun t ↦ gram (hodge n (blade S)) (hodge n t) =
        gram (blade S) t) (isometry_blades S) (by simp) ?_ ?_ w
    · intro a b ha hb
      rw [map_add,gram_add',ha,hb,gram_add']
    · intro z a ha
      rw [map_smul,gram_smul',ha,gram_smul']
  · intro a b ha hb
    rw [map_add,gram_add,ha,hb,gram_add]
  · intro z a ha
    rw [map_smul,gram_smul,ha,gram_smul]

theorem hodge_adjoint : Adjoint (hodge n) (starOp n).symm.toLinearMap := by
  intro v w
  have e : hodge n ((starOp n).symm w) = w := (starOp n).apply_symm_apply w
  exact (congrArg (gram (hodge n v)) e.symm).trans (gram_hodge _ _)

end ANNS.ChapterIII.Bidegree.FiberHodge
