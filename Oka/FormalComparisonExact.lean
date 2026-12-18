module

public import Oka.FormalComparisonStalk
public import Oka.FormalLiftsKrull

/-! Adic completion on stalks is exact for a coherent middle term. Reduction of a completed equation can be checked with any chosen representative. -/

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

theorem ext {x y : complete c K p D I}
    (h : ∀ n, ∃ v, Represents D c p I K x n v ∧ Represents D c p I K y n v) :
    x = y := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  apply AdicCompletion.ext (I := I) (M := G c K p)
  intro n
  obtain ⟨v,hx,hy⟩ := h n
  exact Eq.trans (show AdicCompletion.eval I (G c K p) n x = Submodule.Quotient.mk v from hx)
    (Eq.symm hy)

theorem reduce_zero {z : complete c K p D I} {n : ℕ} {v : G c K p}
    (h : Represents D c p I K z n v) :
    Represents D c p I K z n 0 ↔ InPower c p I K n v := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  unfold Represents at *
  dsimp only at *
  rw [h,Submodule.Quotient.mk_zero,Submodule.Quotient.mk_eq_zero]
  rfl

theorem onto [Epi e] : Function.Surjective (completed D c p I e) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  let _ := structureAt c L p
  exact AdicCompletion.map_surjective I (f := linear c p e) (ComplexStalk.onto c p e)

variable (b : Atlas B)
include b

theorem injective [Mono e] (h : L.IsFiniteType) : Function.Injective (completed D c p I e) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  let _ := structureAt c L p
  have := StalkRing.noetherian D b p
  have := StalkModule.finite c L p h
  exact AdicCompletion.map_injective I (f := linear c p e) (ComplexStalk.injective c e p)

theorem exact {C : ShortComplex (SheafOfModules.{0} S)}
    (h : C.Exact) [Epi C.g] (hf : C.X₂.IsFiniteType) :
    Function.Exact (completed D c p I C.f) (completed D c p I C.g) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c C.X₁ p
  let _ := structureAt c C.X₂ p
  let _ := structureAt c C.X₃ p
  have := StalkRing.noetherian D b p
  have := StalkModule.finite c C.X₂ p hf
  exact exact_map I (linear c p C.f) (linear c p C.g) (ComplexStalk.exact c p h)
    (ComplexStalk.onto c p C.g)

theorem cokernel_exact (h : L.IsFiniteType) :
    Function.Exact (completed D c p I e) (completed D c p I (cokernel.π e)) := by
  let C := ShortComplex.mk e (cokernel.π e) (cokernel.condition e)
  have : Epi C.g := inferInstanceAs (Epi (cokernel.π e))
  exact FormalComparison.exact D c p I b (C := C) (ShortComplex.exact_cokernel e) h
end Oka.Grauert.FormalComparison
