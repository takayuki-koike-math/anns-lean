module

public import ANNS.ChapterIII.PoincareOneOne
public import ANNS.ChapterIII.ScalarBidegree

/-! # ANNS III.2.118. A real scalar primitive on the smaller open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Plurisubharmonic.PotentialCurrent WithFrame Connection
open TensorProduct

namespace Potentials

variable {M : Type} [AddCommGroup M] [Module ℂ M] {a b u v w : Field M n}

theorem as_scalar (h : w ∈ forms M n 0 0) : ∃ f : M, w = f ⊗ₜ[ℂ] (1 : Alg n) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,i,j,rfl⟩ := h
    exact ⟨a,by rw [word_zero,word_zero,mul_one]⟩
  | zero => exact ⟨0,(zero_tmul _ _).symm⟩
  | add _ _ _ _ h k =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := k
    exact ⟨a+b,(add_tmul _ _ _).symm⟩
  | smul c _ _ h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨c • a,(smul_tmul' _ _ _).symm⟩

theorem scalar_injective :
    Injective (fun f : M ↦ f ⊗ₜ[ℂ] (1 : Alg n)) := by
  intro f g e
  have h := congrArg (Bidegree.component (constantPart n)) e
  simpa only [component_pure,constantPart_one,one_smul] using h

variable {R : H n → Module.End ℂ M} {C : M →ₗ⋆[ℂ] M}

theorem from_primitives
    (hr : ∀ x y z,R x (R y z) = R y (R x z))
    (hc : ∀ x z,C (R x z) = R x (C z)) (hh : ∀ z : Field M n,barField C (barField C z) = z)
    (he : w = derivative R .anti u + derivative R .hol v)
    (hw : barField C w = w) (ha : a ∈ forms M n 0 0) (hb : b ∈ forms M n 0 0)
    (ea : derivative R .anti a = barField C u) (eb : derivative R .anti b = v) :
    ∃ f : M,C f = f ∧ w = Complex.I • derivative R .hol
      (derivative R .anti (f ⊗ₜ[ℂ] (1 : Alg n))) := by
  let H := (derivative R .hol).comp (derivative R .anti)
  let z := b - barField C a
  have hz : z ∈ forms M n 0 0 := Submodule.sub_mem _ hb (bar_degree C ha)
  have eq : w = H z := by
    have h : derivative R .hol (barField C a) = u := by
      rw [← show barField C (derivative R .anti a) = derivative R .hol (barField C a)
        from barField_derivative hc .anti a,ea,hh]
    rw [he,show H z = derivative R .hol (derivative R .anti (b - barField C a)) from rfl,
      map_sub,map_sub,eb,eq_neg_of_add_eq_zero_left (double_complex hr (barField C a)).2.2,
      h,sub_neg_eq_add,add_comm]
  have hbz : barField C (H z) = - H (barField C z) := by
    rw [LinearMap.comp_apply,barField_derivative hc,barField_derivative hc]
    exact eq_neg_of_add_eq_zero_right (double_complex hr (barField C z)).2.2
  obtain ⟨e,t⟩ := real_potential H (barField C) (barField C) z (hh z) hbz (by rw [← eq,hw])
  have ht : imaginary (barField C) z ∈ forms M n 0 0 :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hz (bar_degree C hz))
  obtain ⟨f,hf⟩ := as_scalar ht
  rw [hf,barField_basic,map_one] at e
  rw [hf] at t
  exact ⟨f,scalar_injective e,eq.trans t⟩

end Potentials

end ANNS.ChapterIII.LocalDolbeault
