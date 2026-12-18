module

public import Oka.ForsterLocus
public import Oka.ForsterRestrictionEntire
public import Oka.ForsterEmbeddingCriterion

/-! An arbitrary proper holomorphic image in complex n-space is the zero set of n+1 entire functions with zero full pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

open Coordinates _root_.Oka.Grauert.Nullstellensatz

theorem affine_charts (I : Type) [Fintype I] : ChartsLE (space I) (Fintype.card I) :=
  charts_of_closed (ClosedImmersion.of_iso (Iso.refl (space I)))

theorem proper_equations (f : X ⟶ space I) (h : IsProperMap f.base) :
    ∃ g : Fin (Fintype.card I + 1) → entire I, (∀ k, restriction f (g k) = 0) ∧
      ∀ z : I → ℂ, (∀ k, (g k).val z = 0) ↔ ∃ x : X, (f.base x).val = z := by
  obtain ⟨s,hs,u⟩ := proper_zeros (X := X) (Y := space I) (euclidean_stein I)
    (affine_charts I) f h
  refine ⟨fun k => entireEquiv I (s k),fun k => ?_,fun z => ?_⟩
  · change Transfer.pull f.lift.σ ⊤ ((entireEquiv I).symm (entireEquiv I (s k))) = 0
    rw [RingEquiv.symm_apply_apply]
    exact hs k
  · change point z ∈ zeroSet (space I).T s ↔ _
    rw [u]
    exact ⟨fun ⟨x,hx⟩ => ⟨x,congrArg Subtype.val hx⟩,
      fun ⟨x,hx⟩ => ⟨x,Subtype.ext hx⟩⟩
end Oka.Grauert.Forster
