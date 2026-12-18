module

public import Oka.FormalComparisonExact

/-! Control of congruences for general elements of the adic completion, modulo a given power of a local ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule FormalLifts
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y) (I : Ideal (stalk S p))
variable {K L J : SheafOfModules.{0} S} (e : K ⟶ L) (d : L ⟶ J)

theorem rep_mono {z : complete c K p D I} {m n : ℕ} {v : G c K p}
    (h : Represents D c p I K z n v) (le : m ≤ n) :
    Represents D c p I K z m v := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  have e : AdicCompletion.eval I (G c K p) n z = Submodule.Quotient.mk v := h
  change AdicCompletion.eval I (G c K p) m z = Submodule.Quotient.mk v
  exact (AdicCompletion.transitionMap_comp_eval_apply I (G c K p) le z).symm.trans
    (congrArg (AdicCompletion.transitionMap I (G c K p) le) e)

theorem rep_change {z : complete c K p D I} {n : ℕ} {v x : G c K p}
    (h : Represents D c p I K z n v) :
    Represents D c p I K z n x ↔ InPower c p I K n (v - x) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  have e : AdicCompletion.eval I (G c K p) n z = Submodule.Quotient.mk v := h
  change AdicCompletion.eval I (G c K p) n z = Submodule.Quotient.mk x ↔ _
  rw [e,Submodule.Quotient.eq]
  rfl

theorem zero_iff (z : complete c K p D I) :
    z = 0 ↔ ∀ n, Represents D c p I K z n 0 :=
  ⟨fun h n => h.symm ▸ into_zero n,fun h =>
    ext D c p I (fun n => ⟨0,h n,into_zero n⟩)⟩
where
  into_zero (n : ℕ) : Represents D c p I K 0 n 0 := rfl

theorem vanish_iff (z : complete c L p D I) (h : L.IsFiniteType) (b : Atlas B) :
    (∃ x, completed D c p I e x = z) ↔ ∀ n,
      ∃ v : G c K p, Represents D c p I L z n (morph c p e v) := by
  constructor
  · rintro ⟨x,rfl⟩ n
    obtain ⟨v,hv⟩ := represents D c p I (z := x) n
    exact ⟨v,map_rep D c p I e hv⟩
  · intro hv
    apply (cokernel_exact D c p I e b h z).mp
    apply (zero_iff D c p I _).mpr
    intro n
    obtain ⟨v,t⟩ := hv n
    have k := map_rep D c p I (cokernel.π e) t
    rwa [zero_morph c (cokernel.condition e)] at k
end Oka.Grauert.FormalComparison
