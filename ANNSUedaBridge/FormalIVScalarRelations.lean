module

public import ANNSUedaBridge.FormalIVChangeRows

/-! # ANNS IV.2.16. Expressing a vector modulo the kernel of a scalar quotient -/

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
variable {A C : Type} [CommRing A] [CommRing C] {I J : Type} [Fintype J]

theorem lift_combination (f : A →+* C) (hf : Surjective f) (r : J → I → A)
    (a : I → A) (c : J → C) (e : linMap (fun j => f ∘ r j) c = f ∘ a) :
    ∃ v ∈ Submodule.span A (range r), ∀ i, (a-v) i ∈ RingHom.ker f := by
  choose b p using fun j => hf (c j)
  rw [← range_linMap]
  refine ⟨linMap r b,⟨b,rfl⟩,fun i => ?_⟩
  rw [RingHom.mem_ker,Pi.sub_apply,map_sub,sub_eq_zero]
  have u := congrFun e i
  simpa only [linear_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,
    Function.comp_apply,p] using u.symm

end Scalar

end ANNS.ChapterIV.SteinLimit
