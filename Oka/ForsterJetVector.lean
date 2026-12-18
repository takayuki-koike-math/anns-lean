module

public import Oka.ForsterDerivative

/-! A linear coordinate vector of values and first partial derivatives on the ambient domain. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace Frame
variable (F : Forster.Frame M n)

abbrev length := n * (Fintype.card F.I + 1)

def index : Fin F.length ≃ Fin n × Option F.I :=
  Fintype.equivOfCardEq (by simp [length])

def jet (a : F.Row) (z : F.E) (k : Fin F.length) : ℂ :=
  First.eval (F.index k).2 (a (F.index k).1) z

theorem jet_perturb (a b : F.Row) (c : ℂ) {z : F.E} (hz : z ∈ F.D) :
    F.jet (a + c • b) z = F.jet a z + c • F.jet b z :=
  funext fun _ => First.perturb _ _ _ _ hz

def jetMap (z : F.D) : F.Row →ₗ[ℂ] (Fin F.length → ℂ) where
  toFun a := F.jet a z
  map_add' a b := by simpa using F.jet_perturb a b 1 z.property
  map_smul' c a := by
    have e : F.jet 0 z = 0 := by
      have h := F.jet_perturb 0 0 1 z.property
      simpa using h
    simpa only [zero_add,e,RingHom.id_apply] using F.jet_perturb 0 a c z.property

theorem jet_zero {a : F.Row} {z : F.D} (h : F.jetMap z a = 0) (j : Fin n) (k : Option F.I) :
    First.eval k (a j) z = 0 := by
  have e : F.jet a z (F.index.symm (j,k)) = 0 := congrFun h _
  simpa only [jet,Equiv.apply_symm_apply] using e

end Frame
end Oka.Grauert.Forster
