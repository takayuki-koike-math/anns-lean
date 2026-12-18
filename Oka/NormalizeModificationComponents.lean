module

public import Oka.NormalizeSteinEquiv
public import Oka.NormalizeComponentFibre
public import Oka.NormalizeMinimalEquiv

/-! The fibre components of any normal modification correspond to the analytic branches, and hence to the minimal primes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u) (n : Normal B)

namespace IsModification

/-- Analytic branches of the base as actual connected components upstairs. -/
def componentsEquiv (p : X) :
    ConnectedComponents (Fiber j p) ≃ Points A p :=
  (componentFibre j p).trans ((h.steinEquiv n).toEquiv.subtypeEquiv (by
    intro z
    change SteinFactor.δ j z = p ↔ (h.steinEquiv n z).base = p
    rw [h.stein_base n]))

theorem componentsEquiv_mk (y : Fiber j p) :
    (h.componentsEquiv n p (ConnectedComponents.mk y)).val =
      factor h.target h.source u h.dense_normal_part n y := by
  change h.steinEquiv n (componentFibre j p (ConnectedComponents.mk y)).val = _
  rw [componentFibre_mk,← h.stein_factor n]
  rfl

def componentsMinimal (p : X) :
    ConnectedComponents (Fiber j p) ≃ minimalPrimes (baseStalk A p) :=
  (h.componentsEquiv n p).trans (minimalEquiv h.target p)

include h n

theorem components_count (p : X) :
    Nat.card (ConnectedComponents (Fiber j p)) = (minimalPrimes (baseStalk A p)).ncard :=
  Nat.card_congr (h.componentsMinimal n p)

theorem connected_iff_domain : _root_.IsConnected (Fiber j p) ↔ IsDomain (baseStalk A p) := by
  have t : _root_.IsPreconnected (Fiber j p) ↔ IsDomain (baseStalk A p) :=
    (preconnected_iff_components _).trans ((h.componentsEquiv n p).subsingleton_congr.trans
      (single_iff_domain h.target))
  exact ⟨fun e => t.mp e.2,fun e => ⟨h.onto p,t.mpr e⟩⟩

end IsModification
end Oka.Grauert.Normalize
