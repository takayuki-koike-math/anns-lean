module

public import Oka.FormalComparisonRepresentatives
public import Oka.FormalLiftsObstruction

/-! The theorem on formal functions is natural on the entire completed modules. This includes formal classes that do not come from a single germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)

abbrev onMap (I : Ideal (stalk S p)) :=
  completed D c p I (derivedMap u w q)

variable [T2Space X] [T1Space Y] (a : Atlas A) (hp : P.closedAt D)

theorem natural (z : completion u M q c p I) :
    onFibre u N q c p P a hp (onMap u w q c p I z) =
      system u w q c p P (onFibre u M q c p P a hp z) := by
  apply Subtype.ext
  funext n
  obtain ⟨v,hv⟩ := represents D c p I (K := Parameter.image u M q) (z := z) n
  have k := map_rep D c p I (derivedMap u w q) hv
  change (onFibre u N q c p P a hp (completed D c p I (derivedMap u w q) z)).val n =
    level u w q c p P n ((onFibre u M q c p P a hp z).val n)
  rw [on_rep u N q c p P a hp k,on_rep u M q c p P a hp hv]
  exact FormalLifts.natural u w q c p P a hp n v

theorem formal_into (v : E u q c p M) :
    system u w q c p P (onFibre u M q c p P a hp (toCompletion u M q c p I v)) =
      onFibre u N q c p P a hp (toCompletion u N q c p I (pushMap u q c p w v)) := by
  rw [← natural]
  exact congrArg _ (completed_into D c p I (derivedMap u w q) v)
end Oka.Grauert.FormalComparison
