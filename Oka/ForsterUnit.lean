module

public import Oka.ForsterJetTheorem
public import Oka.SharpPower

/-! The structure sheaf has one generator. Its first infinitesimal neighbourhood is the local ring modulo the square of its maximal ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace First
open _root_.Oka.Grauert.Nullstellensatz

abbrev unit (X : AnalyticSpace) := SheafOfModules.unit X.R

theorem unit_bound (X : AnalyticSpace) : BoundedBy (unit X) 1 := by
  let f : Fin 1 → Sec (unit X) ⊤ := fun _ => (1 : Coeff X.R ⊤)
  apply lower_bound f
  apply LocalRank.generates_of_germs X.scalars
  intro x hx
  let _ := StalkModule.structureAt X.scalars (unit X) x
  unfold generates
  dsimp only
  apply top_unique
  intro t _
  obtain ⟨z,rfl⟩ := unitMap_bijective X.scalars x |>.surjective t
  exact Submodule.smul_mem _ z (Submodule.subset_span (Set.mem_range_self (0 : Fin 1)))

def scalarJet (x : X) : X.LocalRing x →+ Jet (unit X) x :=
  let _ := StalkModule.structureAt X.scalars (unit X) x
  (mk (unit X) x).toAddMonoidHom.comp (unitEquiv X.scalars x).toAddEquiv.toAddMonoidHom

theorem scalar_zero (x : X) (z : X.LocalRing x) :
    scalarJet x z = 0 ↔ z ∈ IsLocalRing.maximalIdeal (X.LocalRing x) ^ 2 := by
  rw [← StalkRing.maximal_eq X.T X.atlas x]
  exact (Submodule.Quotient.mk_eq_zero (kernel (unit X) x)).trans
    (unitEquiv_power X.T X.scalars 2 z)

theorem scalar_scale (x : X) (c : ℂ) (z : X.LocalRing x) :
    scalarJet x (X.scalarAt x c * z) = c • scalarJet x z := by
  let _ := StalkModule.structureAt X.scalars (unit X) x
  let e := unitEquiv X.scalars x
  change mk (unit X) x (e (X.scalarAt x c • z)) = c • mk (unit X) x (e z)
  rw [map_smul]
  exact (congrArg (mk (unit X) x) (StalkModule.constant_action X.scalars
    (unit X) x c (e z))).trans (map_smul _ _ _)

theorem scalar_global (x : X) (a : Coeff X.R ⊤) :
    scalarJet x (StalkRing.global X.R x a) = sectionJet (M := unit X) x a :=
  congrArg (mk (unit X) x) (unitEquiv_global X.scalars x a)

end First
end Oka.Grauert.Forster
