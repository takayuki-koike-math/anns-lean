module

public import Oka.FormalComparisonExact
public import Oka.StalkTransport

/-! Reduction modulo a power commutes with the change of local ring induced by restricting to an open set. -/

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
variable {K : SheafOfModules.{0} S}
variable {Z : Type} [TopologicalSpace Z] {A : Functions Z}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable (T : Thickening R A) (d : ℂ →+* Coeff R ⊤) (y : Z) (J : Ideal (stalk R y))
variable {L : SheafOfModules.{0} R}
variable (e : stalk S p ≃+* stalk R y) (t : G c K p ≃ₗ[ℂ] G d L y)
variable (hi : Ideal.map e I = J) (ht : ∀ a v, t (act a v) = act (e a) (t v))

theorem transport_rep {z : complete c K p D I} {n : ℕ} {v : G c K p} :
    Represents D c p I K z n v ↔
      Represents T d y J L (StalkModule.transport c K p D d L y T I J e t hi ht z) n (t v) := by
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := structureAt c K p
  let _ := StalkModule.tower c K p
  let _ := StalkRing.ring T y
  let _ := Module.compHom (stalk R y) (StalkModule.constants d y)
  let _ := structureAt d L y
  let _ := StalkModule.tower d L y
  let a := Tower.pieceTransport I J e t hi ht n
  change AdicCompletion.eval I (G c K p) n z = Submodule.Quotient.mk v ↔
    (Tower.transport I J e t hi ht z).val n = Submodule.Quotient.mk (t v)
  rw [Tower.transport_apply,← Tower.pieceTransport_mk I J e t hi ht]
  exact a.injective.eq_iff.symm

theorem restrict_rep {z : complete d L y T J} {n : ℕ} {v : G d L y}
    (h : Represents T d y J L z n v) :
    Represents D c p I K ((StalkModule.transport c K p D d L y T I J e t hi ht).symm z)
      n (t.symm v) := by
  apply (transport_rep D c p I T d y J e t hi ht).mpr
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact h
end Oka.Grauert.FormalComparison
