module

public import ANNSUedaBridge.AxisShift

/-! # ANNS IV.3.4. Taylor expansion modulo the powers of the ideal at each point of the center. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}


open Homogeneous
namespace Dilation
variable (d : Dilation C)
variable {p : C} {W : Set X} {f g : X → ℂ}

namespace Split
variable {d} (s : d.Split)

include s

theorem weight_kills (p : C) (n : ℕ) (a : Stalk p.val)
    (h : a ∈ ideal C p.val ^ (n+1)) : d.coefficient p n a = 0 := by
  induction n generalizing a with
  | zero => exact d.zero_ideal _ _ (by rwa [zero_add,pow_one] at h)
  | succ n ih =>
    let u := s.axis p
    rw [← u.generates,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
    obtain ⟨b,rfl⟩ := h
    rw [pow_succ',mul_assoc,d.linear_shift u]
    have v : u.w^(n+1)*b ∈ ideal C p.val ^ (n+1) := by
      rw [← u.generates,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    rw [ih _ v,mul_zero]

theorem split_first (p : C) (a : Stalk p.val) :
    ∃ b : Stalk p.val,a - d.coefficient p 0 a = (s.axis p).w * b ∧
      ∀ n,d.coefficient p (n+1) a = (s.axis p).w * d.coefficient p n b := by
  have h := d.in_ideal p a
  rw [← (s.axis p).generates,Ideal.mem_span_singleton] at h
  obtain ⟨b,hb⟩ := h
  refine ⟨b,hb,fun n => ?_⟩
  have r := congrArg (d.coefficient p (n+1)) hb
  rwa [map_sub,d.nonconstant_projection s,sub_zero,d.linear_shift (s.axis p)] at r

theorem expansion_mod (p : C) (n : ℕ) (a : Stalk p.val) :
    a - ∑ k ∈ Finset.range (n+1),d.coefficient p k a ∈ ideal C p.val ^ (n+1) := by
  induction n generalizing a with
  | zero => simpa using d.in_ideal p a
  | succ n ih =>
    obtain ⟨b,e,h⟩ := s.split_first p a
    have t : (s.axis p).w ∈ ideal C p.val := by
      rw [← (s.axis p).generates]
      exact Ideal.subset_span (mem_singleton _)
    rw [Finset.sum_range_succ']
    simp_rw [h]
    rw [← Finset.mul_sum,← sub_sub,sub_right_comm,e,← mul_sub,pow_succ' _ (n+1)]
    exact Ideal.mul_mem_mul t (ih b)

end Split
end Dilation
end
end ANNS.ChapterIV.JetTopology
