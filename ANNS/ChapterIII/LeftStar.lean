module

public import ANNS.ChapterIII.PerfectTopPair

/-! # ANNS III.2.105. Complex-linear Hodge star with star u on the left (Appendix p.902) -/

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

/-- Orthonormal coframe, normalized using ωⁿ/n!. -/
def hodge (n : ℕ) : Module.End ℂ (Alg n) :=
  (exteriorBasis n).constr ℂ (fun S ↦ phase S • barAlg n (blade Sᶜ))

theorem hodge_blade (S : Idx n) :
    hodge n (blade S) = phase S • barAlg n (blade Sᶜ) :=
  Module.Basis.constr_basis _ _ _ _

theorem hodge_pair_basis (S T : Idx n) :
    density n (hodge n (blade S) * barAlg n (blade T)) = gram (blade S) (blade T) := by
  rw [hodge_blade,smul_mul_assoc,← map_mul,map_smul,density_bar,density_right,
    smul_eq_mul,gram_basis]
  split
  · exact phase_unit _
  · simp

theorem hodge_pair (v w : Alg n) :
    density n (hodge n v * barAlg n w) = gram v w := by
  refine blades (fun t ↦ density n (hodge n t * barAlg n w) = gram t w)
    ?_ (by simp) ?_ ?_ v
  · intro S
    refine blades (fun t ↦ density n (hodge n (blade S) * barAlg n t) =
        gram (blade S) t) (hodge_pair_basis S) (by simp) ?_ ?_ w
    · intro a b ha hb
      rw [map_add,mul_add,map_add,ha,hb,gram_add']
    · intro z a ha
      rw [barAlg_smul,mul_smul_comm,map_smul,ha,gram_smul',smul_eq_mul]
  · intro a b ha hb
    rw [map_add,add_mul,map_add,ha,hb,gram_add]
  · intro z a ha
    rw [map_smul,smul_mul_assoc,map_smul,ha,gram_smul,smul_eq_mul]

theorem hodge_unique (h : ∀ t,density n (w * barAlg n t) = gram v t) :
    w = hodge n v :=
  pair_ext fun t ↦ (h t).trans (hodge_pair _ _).symm

end ANNS.ChapterIII.Bidegree.FiberHodge
