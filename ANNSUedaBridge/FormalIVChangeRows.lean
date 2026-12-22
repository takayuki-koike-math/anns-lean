module

public import ANNSUedaBridge.FormalTensorFree

/-! # ANNS IV.2.16. Presentations under surjective changes of the scalar ring -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Scalar
open FormalSpace.Completed.Division
variable {A C : Type} [CommRing A] [CommRing C] {I K : Type} [Fintype I] [Fintype K]
variable {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module C N]
variable (f : A →+* C) (u : M →+ N) (act : ∀ a z, u (a • z) = f a • u z)

include act in
theorem row_map (s : I → M) (a : I → A) :
    u (linMap s a) = linMap (u ∘ s) (f ∘ a) := by
  simp only [linear_apply,map_sum,act,Function.comp_apply]

include act in
theorem row_onto (hu : Surjective u) {s : I → M}
    (g : Submodule.span A (range s) = ⊤) :
    Submodule.span C (range (u ∘ s)) = ⊤ := by
  rw [← range_linMap,LinearMap.range_eq_top] at g ⊢
  intro w
  obtain ⟨z,rfl⟩ := hu w
  obtain ⟨a,rfl⟩ := g z
  exact ⟨f ∘ a,(row_map f u act s a).symm⟩

include act in
theorem row_relations (hf : Surjective f)
    (ker : ∀ z, u z = 0 ↔ z ∈ RingHom.ker f • (⊤ : Submodule A M))
    {s : I → M} (g : Submodule.span A (range s) = ⊤) {r : K → I → A}
    (p : LinearMap.ker (linMap (A := A) s) = Submodule.span A (range r)) :
    LinearMap.ker (linMap (A := C) (u ∘ s)) =
      Submodule.span C (range (fun k => f ∘ r k)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro b hb
    choose a e using fun i => hf (b i)
    have t : f ∘ a = b := funext e
    have y : u (linMap s a) = 0 := by
      rw [row_map f u act,t]
      exact hb
    have z := (ker _).mp y
    rw [← g,← pow_one (RingHom.ker f)] at z
    obtain ⟨c,d,l⟩ := (span_part (I := RingHom.ker f) (n := 0) s (linMap s a)).mp z
    have q : a-c ∈ LinearMap.ker (linMap (A := A) s) := by
      rw [LinearMap.mem_ker,map_sub,l,sub_self]
    rw [p,Submodule.mem_span_range_iff_exists_fun] at q
    obtain ⟨v,rfl'⟩ := q
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨f ∘ v,?_⟩
    funext i
    have di : f (c i) = 0 := by simpa only [Nat.zero_add,pow_one,RingHom.mem_ker] using d i
    have ei := congrArg f (congrFun rfl' i)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,Pi.sub_apply,
      map_sub,di,sub_zero,e,Function.comp_apply] using ei
  · rintro _ ⟨k,rfl⟩
    change linMap (u ∘ s) (f ∘ r k) = 0
    rw [← row_map f u act]
    have h : r k ∈ LinearMap.ker (linMap (A := A) s) := p.ge (Submodule.subset_span (mem_range_self k))
    rw [LinearMap.mem_ker] at h
    rw [h,map_zero]

end Scalar

end ANNS.ChapterIV.SteinLimit
