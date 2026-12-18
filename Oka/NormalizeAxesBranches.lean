module

public import Oka.NormalizeAxesNormalization
public import Oka.NormalizeSpecifiedFibre
public import Oka.NormalizeModificationNormal

/-! Two analytic branches and two minimal primes at the origin, with a single branch elsewhere. -/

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

local instance branchLC : LocallyCompactSpace (Crossing.axes E F) :=
  (Stein.locallyClosed (fun p _ => Crossing.analytic E F p)).locallyCompactSpace

local instance sourceLC : LocallyCompactSpace (separated E F) :=
  (Stein.locallyClosed (fun p _ => separated_analytic E F p)).locallyCompactSpace

variable [Nontrivial E] [Nontrivial F]

theorem two_primes : (minimalPrimes (baseStalk (target E F) (origin E F))).ncard = 2 :=
  ((recognized E F).fibre_count _).symm.trans (over_count E F)

theorem two_branches : (fibre (target E F) (origin E F)).ncard = 2 :=
  (branch_count (recognized E F).target _).trans (two_primes E F)

theorem not_domain : ¬ IsDomain (baseStalk (target E F) (origin E F)) := by
  intro d
  have k := ((recognized E F).domain_iff).mp d
  exact left_ne_right E F 0 0 (congrArg Subtype.val
    (k.elim ⟨left E F 0,rfl⟩ ⟨right E F 0,rfl⟩))

theorem domain_iff (x : Crossing.axes E F) :
    IsDomain (baseStalk (target E F) x) ↔ x ≠ origin E F := by
  refine ⟨fun i e => ?_,fun h =>
    (regular_normal (reg_of_ne E F x h)).domain (recognized E F).target⟩
  subst x
  exact not_domain E F i

theorem iso_iff (x : Crossing.axes E F) : IsoNear (morphism E F) x ↔ x ≠ origin E F := by
  rw [(recognized E F).iso_iff]
  exact ⟨fun i => (domain_iff E F x).mp (i.domain (recognized E F).target),
    fun h => regular_normal (reg_of_ne E F x h)⟩

end TwoAxes
end Oka.Grauert.Normalize
