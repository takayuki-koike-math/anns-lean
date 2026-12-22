module

public import ANNSUedaBridge.CompletedRealization
public import ANNSUedaBridge.CompletionLinear

/-! # ANNS IV.2.28. A closed subspace of the product of the finite stages. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

variable {I : Type} {T : I → Opens C}

open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology
open Oka.Grauert
open scoped Center.Layer

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)

include hr hc

abbrev Model (C : Set X) (n : ℕ) := Fin (Module.finrank ℂ (jets C n).HOne) → ℂ

abbrev ProductSpace (C : Set X) := ∀ n,Model C n

/-- Bonding maps in finite-dimensional coordinates. -/
def matrix (n : ℕ) : Model C (n+1) →ₗ[ℂ] Model C n :=
  (Panels.coordinates hr hc n).toLinearMap.comp
    ((Center.Layer.cutLinear C n).comp (Panels.coordinates hr hc (n+1)).symm.toLinearMap)

theorem matrix_apply (n : ℕ) (x : (jets C (n+1)).HOne) :
    matrix hr hc n (Panels.coordinates hr hc (n+1) x) =
      Panels.coordinates hr hc n (transition C (Nat.le_succ n) x) := by
  change Panels.coordinates hr hc n (Center.Layer.cutLinear C n
    ((Panels.coordinates hr hc (n+1)).symm (Panels.coordinates hr hc (n+1) x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The projective limit as a closed subspace of a countable product. -/
def projective : Submodule ℂ (ProductSpace C) where
  carrier := {a | ∀ n,matrix hr hc n (a (n+1)) = a n}
  zero_mem' := fun n => map_zero (matrix hr hc n)
  add_mem' {a b} ha hb n := (map_add (matrix hr hc n) (a (n+1)) (b (n+1))).trans (congrArg₂ (· + ·) (ha n) (hb n))
  smul_mem' z a ha n := (map_smul (matrix hr hc n) z (a (n+1))).trans (congrArg (z • ·) (ha n))

theorem projective_closed : IsClosed (projective hr hc : Set (ProductSpace C)) := by
  change IsClosed {a : ProductSpace C | ∀ n,matrix hr hc n (a (n+1)) = a n}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq
    ((matrix hr hc n).continuous_of_finiteDimensional.comp (continuous_apply _))
    (continuous_apply _)

theorem projective_complete : CompleteSpace (projective hr hc) :=
  (projective_closed hr hc).isComplete.completeSpace_coe

end JetSystem
end
end ANNS.ChapterIV.JetTopology
