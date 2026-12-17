module

public import ANNS.ChapterIII.MetricPositive

/-! # ANNS III.2.21. The positive squared norm of a local holomorphic frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

theorem frame_ne (ha : x ∈ a.base) : a.basisVector x 0 ≠ 0 := by
  intro e
  have t := a.frame.read_write (a.valid ha) (Pi.single 0 1)
  change a.frame.read x (a.basisVector x 0) = _ at t
  rw [e,map_zero] at t
  exact one_ne_zero (by simpa using (congrFun t 0).symm : (1 : ℂ) = 0)

theorem frame_span (ha : x ∈ a.base) (v : V x) :
    v = a.frame.read x v 0 • a.basisVector x 0 := by
  simpa only [a.frame.write_read (a.valid ha),Fin.sum_univ_one] using
    a.basis_expand x (a.frame.read x v)

/-- The number aⱼ, in the convention eₖ = gⱼₖ eⱼ. -/
def lengthSq (x : X) : ℝ := (h.form x (a.basisVector x 0) (a.basisVector x 0)).re

theorem lengthSq_coe (x : X) :
    (h.lengthSq a x : ℂ) = h.form x (a.basisVector x 0) (a.basisVector x 0) :=
  Complex.conj_eq_iff_re.mp (h.symm _ _ _).symm

theorem lengthSq_pos (ha : x ∈ a.base) : 0 < h.lengthSq a x := by
  rw [← Complex.zero_lt_real,lengthSq_coe]
  exact h.pos _ _ (frame_ne a ha)

theorem pair_line (ha : x ∈ a.base) (u v : V x) :
    h.form x u v = (a.frame.read x u 0 * conj (a.frame.read x v 0)) * h.lengthSq a x := by
  calc
    _ = h.form x (a.frame.read x u 0 • a.basisVector x 0)
          (a.frame.read x v 0 • a.basisVector x 0) := by rw [← frame_span a ha,← frame_span a ha]
    _ = _ := by
      rw [map_smul (h.form x),LinearMap.smul_apply,map_smulₛₗ,smul_eq_mul,smul_eq_mul,mul_assoc,lengthSq_coe]

theorem lengthSq_change (ha : x ∈ a.base) :
    h.lengthSq b x = ‖a.coefficient b 0 0 x‖ ^ 2 * h.lengthSq a x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow,h.lengthSq_coe b,h.pair_line a ha]
  exact congrArg (· * (h.lengthSq a x : ℂ)) (Complex.mul_conj' _)

theorem coeff_ne (ha : x ∈ a.base) (hb : x ∈ b.base) : a.coefficient b 0 0 x ≠ 0 := by
  intro e
  have t := frame_span a ha (b.basisVector x 0)
  change _ = a.coefficient b 0 0 x • _ at t
  rw [e,zero_smul] at t
  exact frame_ne b hb t

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
