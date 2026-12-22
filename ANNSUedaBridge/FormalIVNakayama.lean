module

public import ANNSUedaBridge.FormalIVChangeRows

/-! # ANNS IV.2.16. Lifting generators through a residue homomorphism -/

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

theorem row_lift {A C : Type} [CommRing A] [CommRing C]
    {I : Type} [Fintype I] {M N : Type} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [AddCommGroup N] [Module C N]
    (f : A →+* C) (u : M →+ N) (act : ∀ a z, u (a • z) = f a • u z)
    (hf : Surjective f) (J : Ideal A) (j : J ≤ Ring.jacobson A)
    (ker : ∀ z, u z = 0 → z ∈ J • (⊤ : Submodule A M))
    {s : I → M} (g : Submodule.span C (range (u ∘ s)) = ⊤) :
    Submodule.span A (range s) = ⊤ := by
  rw [← range_linMap,LinearMap.range_eq_top] at g
  rw [← range_linMap,eq_top_iff]
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top j
  intro z _
  obtain ⟨b,e⟩ := g (u z)
  choose a v using fun i => hf (b i)
  refine Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,z - linMap s a,ker _ ?_,add_sub_cancel _ _⟩
  rw [map_sub,row_map f u act,show f ∘ a = b from funext v,e,sub_self]

end Scalar

end ANNS.ChapterIV.SteinLimit
