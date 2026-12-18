module

public import Oka.NormalizeAxesInverses
public import Oka.NormalizeEmbeddedNormal

/-! Normalization of a coordinate crossing, with its exact exceptional locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

namespace TwoAxes

local instance targetLC : LocallyCompactSpace (Crossing.axes E F) :=
  (Stein.locallyClosed (fun p _ => Crossing.analytic E F p)).locallyCompactSpace

theorem source_normal : Normal (source E F) := by
  intro z
  exact regular_normal ((subspace_reg (fun t _ => separated_analytic E F t) z).mpr (smooth E F z))

variable [Nontrivial E] [Nontrivial F]

theorem not_normal : ¬ NormalAt (target E F) (origin E F) := by
  intro n
  have t := (subspace_normal (fun z _ => Crossing.analytic E F z) (origin E F)).mp n
  obtain ⟨w,_,i⟩ := Crossing.nontrivial_idempotent E F
  exact i (t w)

theorem regular (x : Crossing.axes E F) : x ∈ reg (target E F) ↔ x ≠ origin E F := by
  refine ⟨fun i e => ?_,reg_of_ne E F x⟩
  subst x
  exact not_normal E F (regular_normal i)

theorem recognized : IsNormalization (morphism E F) := by
  refine normalization_of_inverse (subspace_atlas (fun z _ => Crossing.analytic E F z))
    (subspace_atlas (fun t _ => separated_analytic E F t)) _ (source_normal E F)
    (proper E F) (onto E F) (finiteOver E F) ?_ (fun p hp => inverse E F p ((regular E F p).mp hp))
  exact (dense E F).mono fun z hz =>
    (subspace_reg (fun p _ => Crossing.analytic E F p) (forgetMark E F z)).mpr hz

theorem exceptional_eq : exceptional (target E F) = {origin E F} := by
  ext x
  refine ⟨fun h => ?_,fun e => ?_⟩
  · exact Classical.byContradiction fun i => h (regular_normal (reg_of_ne E F x i))
  rw [show x = origin E F from e]
  exact not_normal E F

end TwoAxes
end Oka.Grauert.Normalize
