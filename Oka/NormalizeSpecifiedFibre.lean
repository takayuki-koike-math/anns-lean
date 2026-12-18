module

public import Oka.NormalizeCompareHomeomorph
public import Oka.NormalizeMinimalEquiv

/-! The fibres of any specified normalization as the sets of minimal primes. -/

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
variable [T2Space Y] (h : IsNormalization u)

namespace IsNormalization

def pointsEquiv (p : X) : Fiber j p ≃ Points A p :=
  h.homeo.toEquiv.subtypeEquiv (by
    intro y
    change j y = p ↔ (h.compare y).base = p
    rw [h.compare_base])

def primes (p : X) : Fiber j p ≃ minimalPrimes (baseStalk A p) :=
  (h.pointsEquiv p).trans (minimalEquiv h.target p)

include h

theorem fibre_count (p : X) :
    (Fiber j p).ncard = (minimalPrimes (baseStalk A p)).ncard := Nat.card_congr (h.primes p)

theorem domain_iff :
    IsDomain (baseStalk A p) ↔ Subsingleton (Fiber j p) :=
  (single_iff_domain h.target).symm.trans (h.pointsEquiv p).symm.subsingleton_congr

theorem domain_of_injective (e : Function.Injective j) (p : X) :
    IsDomain (baseStalk A p) := by
  rw [h.domain_iff]
  constructor
  intro y z
  exact Subtype.ext (e ((show j y.val = p from y.property).trans
    (show j z.val = p from z.property).symm))

end IsNormalization
end Oka.Grauert.Normalize
