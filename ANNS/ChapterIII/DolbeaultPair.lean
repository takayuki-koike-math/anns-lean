module

public import ANNS.ChapterIII.ExteriorBidegree
public import ANNS.ChapterIII.WirtingerProducts

/-! # ANNS III.1.10. The two Wirtinger combinations of commuting directional derivatives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

variable {M : Type} [AddCommGroup M] [Module ℂ M]

def phaseD : Side → ℂ
  | .hol => -I
  | .anti => I

/-- For either type, (∂xⱼ ± i ∂yⱼ)/2. -/
def partialOp (R : H n → Module.End ℂ M) (s : Side) (i : Fin n) : Module.End ℂ M :=
  (1/2:ℂ) • (R (OneOne.e i) + phaseD s • R (I • OneOne.e i))

def derivative (R : H n → Module.End ℂ M) (s : Side) : Module.End ℂ (Field M n) :=
  derive s (partialOp R s)

theorem partialOp_apply (R : H n → Module.End ℂ M) (s : Side) (i : Fin n) (a : M) :
    partialOp R s i a =
    (1/2:ℂ) • (R (OneOne.e i) a + phaseD s • R (I • OneOne.e i) a) := rfl

theorem partial_comm {R : H n → Module.End ℂ M} (hm : ∀ u v a, R u (R v a) = R v (R u a))
    (s t : Side) (i j : Fin n) (a : M) :
    partialOp R s i (partialOp R t j a) = partialOp R t j (partialOp R s i a) := by
  have h (u : H n) (v : M) : R u (partialOp R t j v) = partialOp R t j (R u v) := by
    rw [partialOp_apply,map_smul,map_add,map_smul,hm u,hm u,partialOp_apply]
  rw [partialOp_apply,h,h,← map_smul,← map_add,← map_smul]
  rfl

theorem double_complex {R : H n → Module.End ℂ M}
    (hm : ∀ u v a, R u (R v a) = R v (R u a)) (w : Field M n) :
    derivative R .hol (derivative R .hol w) = 0 ∧
    derivative R .anti (derivative R .anti w) = 0 ∧
    derivative R .hol (derivative R .anti w) + derivative R .anti (derivative R .hol w) = 0 :=
  ⟨square _ _ (partial_comm hm .hol .hol) w,
    square _ _ (partial_comm hm .anti .anti) w,mixed _ _ _ _ (partial_comm hm .hol .anti) w⟩

end ANNS.ChapterIII.Bidegree
