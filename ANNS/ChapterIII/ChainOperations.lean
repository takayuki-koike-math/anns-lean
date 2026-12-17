module

public import ANNS.ChapterIII.DifferentialWedge

/-! # ANNS III.1, (125). Naturality of d and dᶜ for a map of double complexes -/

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

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

variable {m : ℕ} {R : H m → Module.End ℂ M} {S : H n → Module.End ℂ N}

theorem derive_prepend_zero (D : Fin n → Module.End ℂ M) (s t : Side) (i : Fin n) (v : Field M n) :
    derive s D (prepend t i v) + prepend t i (derive s D v) = 0 := by
  rw [derive_prepend,neg_add_cancel]

theorem cancel_on_fields {a b c : Field M n} (h : a + c = b + c) : a = b := add_right_cancel h

theorem intertwine_dc (L : Field M m →ₗ[ℂ] Field N n)
    (h : ∀ s w, L (derivative R s w) = derivative S s (L w)) (w : Field M m) :
    L (dc R w) = dc S (L w) := by
  simp only [dc,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,h]

theorem intertwine_d (L : Field M m →ₗ[ℂ] Field N n)
    (h : ∀ s w, L (derivative R s w) = derivative S s (L w)) (w : Field M m) :
    L (d R w) = d S (L w) := by
  simp only [d,LinearMap.add_apply,map_add,h]

end ANNS.ChapterIII.Bidegree
