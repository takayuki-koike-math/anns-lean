module

public import Oka.NormalizeCusp
public import Oka.NormalizeSpecifiedFibre
public import Oka.NormalizeModificationNormal

/-! The cusp has just one analytic branch, but the normalization is not locally biholomorphic at the origin. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap


namespace Cuspidal

local instance branchLC : LocallyCompactSpace Cusp.curve :=
  (Stein.locallyClosed analytic).locallyCompactSpace

local instance lineLC : LocallyCompactSpace Cusp.line :=
  (Stein.locallyClosed Cusp.finite.space).locallyCompactSpace

theorem domain (x : Cusp.curve) : IsDomain (baseStalk target x) :=
  recognized.domain_of_injective bijective.1 x

theorem one_branch (x : Cusp.curve) : Subsingleton (Points target x) :=
  (single_iff_domain recognized.target).mpr (domain x)

theorem branches (x : Cusp.curve) : (fibre target x).ncard = 1 := by
  change Nat.card (Points target x) = 1
  have := one_branch x
  have : Nonempty (Points target x) := ⟨⟨lift recognized.target x,base_lift recognized.target x⟩⟩
  exact Nat.card_unique

theorem iso_iff (x : Cusp.curve) : IsoNear morphism x ↔ x ≠ origin :=
  recognized.iso_iff.trans (normal_iff x)

theorem noniso : ¬ IsoNear morphism origin := (iso_iff origin).not.mpr (not_not.mpr rfl)

theorem failure : ¬ DescendsAt morphism origin :=
  fun t => not_normal ((recognized.modification.descends_iff recognized.normal).mp t)

end Cuspidal
end Oka.Grauert.Normalize
