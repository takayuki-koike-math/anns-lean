module

public import Oka.ForsterRows
public import Oka.ForsterPatchSquare
public import Oka.ForsterJetSelection

/-! The ambient first-jet map controls the first infinitesimal neighbourhood in the module stalk. -/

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

abbrev kernel (M : SheafOfModules.{0} X.R) (x : X) := LocalRank.powers X.T X.scalars M x 2

abbrev Jet (M : SheafOfModules.{0} X.R) (x : X) := G X.scalars M x ⧸ kernel M x

abbrev mk (M : SheafOfModules.{0} X.R) (x : X) :
    G X.scalars M x →ₗ[ℂ] Jet M x := (kernel M x).mkQ

abbrev sectionJet (x : X) (s : Sec M ⊤) : Jet M x := mk M x (atGerm s x)

end First

namespace Frame

variable (F : Forster.Frame M n)

def linear (h : x ∈ F.U) : F.Row →ₗ[ℂ] G X.scalars M x where
  toFun := F.value h
  map_add' := F.add h
  map_smul' := F.scaled h

theorem jet_kernel (h : x ∈ F.U) (a : F.Row) (ha : F.jetMap (F.center h) a = 0) :
    F.linear h a ∈ First.kernel M x := by
  let _ := StalkModule.structureAt X.scalars M x
  change F.value h a ∈ StalkRing.maximal X.T x ^ 2 •
    (⊤ : Submodule (X.LocalRing x) (G X.scalars M x))
  rw [F.formula,combine,Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem_smul ?_ Submodule.mem_top)
  rw [StalkRing.maximal_eq X.T X.atlas x]
  exact F.P.to_square ⟨x,h⟩ (a j) (F.jet_zero ha j)

end Frame
end Oka.Grauert.Forster
