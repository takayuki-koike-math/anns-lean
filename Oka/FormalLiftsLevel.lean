module

public import Oka.FormalLiftsStalk
public import Oka.AdicFibreNaturality

/-! Ordinary cohomology of the infinitesimal fibres is functorial in the coefficient sheaf. The same morphism intertwines all restriction maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)

abbrev term (n : ℕ) : truncation u M p P n ⟶ truncation u N p P n :=
  termMap (openLift u P.U) (cut (f := f) w P.U) P.list n

abbrev fibre (n : ℕ) : fibreSheaf u M p P n ⟶ fibreSheaf u N p P n :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{0} (fibreInc f P.U P.x)).map
    ((SheafOfModules.toSheaf _).map (term u w p P n))

def level (n : ℕ) :
    ↥(cohomology u M q c p P n) →ₗ[ℂ] ↥(cohomology u N q c p P n) :=
  Canonical.viaMap (term u w p P n) (openLift u P.U).σ q (subScalars P.U c)
    (fibreInc f P.U P.x)

theorem level_apply (n : ℕ) (v : cohomology u M q c p P n) :
    level u w q c p P n v = Sheaf.H.map (fibre u w p P n) q v := rfl

theorem restrict_level (k n : ℕ) (v : cohomology u M q c p P (k+n)) :
    transition u N q c p P k n (level u w q c p P (k+n) v) =
      level u w q c p P n (transition u M q c p P k n v) := by
  rw [transition_apply,level_apply,level_apply,transition_apply,
    ← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply]
  unfold fibre fibreMap term reduction
  rw [← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,termMap_down]

def system : compatible u M q c p P →ₗ[ℂ] compatible u N q c p P :=
  Tower.map (level u w q c p P) (restrict_level u w q c p P)
end Oka.Grauert.FormalLifts
