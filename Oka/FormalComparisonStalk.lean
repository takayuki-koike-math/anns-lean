module

public import Oka.FormalComparisonAlgebra
public import Oka.StalkCompletion
public import Oka.ComplexStalkExact

/-! The actual adic completion of a sheaf morphism on a stalk, retaining the scalar action and each reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y) (I : Ideal (stalk S p))
variable {K L J : SheafOfModules.{0} S} (e : K ⟶ L) (d : L ⟶ J)

def linear :
    let _ := structureAt c K p
    let _ := structureAt c L p
    G c K p →ₗ[stalk S p] G c L p :=
  let _ := structureAt c K p
  let _ := structureAt c L p
  { toFun := morph c p e
    map_add' := map_add _
    map_smul' := act_natural c p e }

def completed : ↥(complete c K p D I) →ₗ[ℂ] ↥(complete c L p D I) :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := structureAt c K p
  let _ := structureAt c L p
  let _ := tower c K p
  let _ := tower c L p
  ((AdicCompletion.map I (linear c p e)).restrictScalars (stalk S p)).restrictScalars ℂ

theorem completed_into (x : G c K p) :
    completed D c p I e (into c K p D I x) = into c L p D I (morph c p e x) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  let _ := structureAt c L p
  exact AdicCompletion.map_of I (linear c p e) x

def Represents (K : SheafOfModules.{0} S) (z : complete c K p D I) (n : ℕ) (x : G c K p) :=
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  AdicCompletion.eval I (G c K p) n z = Submodule.Quotient.mk x

theorem represents {z : complete c K p D I} (n : ℕ) : ∃ x, Represents D c p I K z n x := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  obtain ⟨x,e⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I (G c K p) n z)
  exact ⟨x,e.symm⟩

theorem map_rep {z : complete c K p D I} {n : ℕ} {x : G c K p}
    (h : Represents D c p I K z n x) :
    Represents D c p I L (completed D c p I e z) n (morph c p e x) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  let _ := structureAt c L p
  exact reduce_map I (linear c p e) (n := n) (x := z) (v := x) h

theorem into_rep (x : G c K p) (n : ℕ) :
    Represents D c p I K (into c K p D I x) n x := rfl
end Oka.Grauert.FormalComparison
