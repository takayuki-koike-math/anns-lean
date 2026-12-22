module

public import ANNSUedaBridge.FormalIVTensorTransition

/-! # ANNS IV.2.16. The induced maps on the actual stalk tensor products -/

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


namespace Fibre
open Descent.Twist.LocalCoordinates TensorStalk
open PullbackStalk (atBase preimage pure_germ)
open scoped TensorProduct

variable {X Y : RingedSpace.{0}} (f : X ⟶ Y) (x : X) {M : Modules.Mod Y} {N : Modules.Mod X}
    (g : (Modules.inverse f).obj M ⟶ N)

def change :
    letI := PullbackStalk.algebra f x
    X.presheaf.stalk x ⊗[Y.presheaf.stalk (atBase f x)] stalk M (atBase f x) →ₗ[X.presheaf.stalk x]
      stalk N x :=
  letI := PullbackStalk.algebra f x
  (pointMap x g).comp (PullbackStalk.linearEquiv f x M).toLinearMap

theorem change_germ {U : Opens Y} (b : atBase f x ∈ U)
    (a : X.presheaf.stalk x) (s : ↥(M.val.obj (op U))) :
    change f x g (PullbackStalk.pure f x M a (Descent.Twist.LocalCoordinates.germ M b s)) =
      a • Descent.Twist.LocalCoordinates.germ N (show x ∈ preimage f U from b) (((Modules.homEquiv f M N) g).val.app (op U) s) := by
  change pointMap x g (PullbackStalk.linearEquiv f x M
    (PullbackStalk.pure f x M a (Descent.Twist.LocalCoordinates.germ M b s))) = _
  rw [pure_germ,map_smul,pointMap_germ]
  rfl

theorem bijective_iff :
    (∀ x : X, Bijective (change f x g)) ↔ IsIso g := by
  constructor
  · intro h
    have p (x : X) : Bijective (pointMap x g) := by
      have q : Bijective ((pointMap x g) ∘ (PullbackStalk.linearEquiv f x M)) := h x
      exact ((PullbackStalk.linearEquiv f x M).bijective.of_comp_iff _).mp q
    have : Mono g := (TensorStalk.mono_iff (X := X) _).mpr fun x => (p x).1
    have : Epi g := (TensorStalk.epi_iff (X := X) _).mpr fun x => (p x).2
    exact isIso_of_mono_of_epi _
  intro h x
  exact (show Bijective (pointMap x g) from
    ⟨(TensorStalk.mono_iff (X := X) _).mp inferInstance x,
      (TensorStalk.epi_iff (X := X) _).mp inferInstance x⟩).comp
    (PullbackStalk.linearEquiv f x M).bijective

end Fibre

end ANNS.ChapterIV.SteinLimit
