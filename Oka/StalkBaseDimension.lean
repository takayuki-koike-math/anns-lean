module

public import Oka.StalkBaseChange
public import Oka.ParameterDimension

/-! Numerical criterion for base change on stalks. The failure of surjectivity is measured by next-degree torsion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
variable (M) (z : Coeff S ⊤) (q : ℕ)
open Cartan Serre
variable (a : Atlas A) (b : Atlas B) (hp : ZeroOnlyAt D z p)
variable (c : ℂ →+* Coeff S ⊤) (h : Regular u M z)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable [T1Space Y]
open ComplexStalk


abbrev hdim :=
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  Module.finrank ℂ ((under (fibre u M z)).H q)

abbrev reductionDim (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
    (L : SheafOfModules.{0} S) (p : Y) (z : Coeff S ⊤) :=
  Module.finrank ℂ (Reduction D c L p z)

abbrev torsionDim (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
    (L : SheafOfModules.{0} S) (p : Y) (z : Coeff S ⊤) :=
  Module.finrank ℂ (Killed D c L p z)

include a hp h hc hf hM

theorem stalk_finite :
    FiniteDimensional ℂ (Reduction D c (image u M q) p z) ∧
    FiniteDimensional ℂ (Killed D c (image u M (q+1)) p z) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  have := finite_fibre u M z q a b hp c hc hf hM
  exact (stalk_exact u M z q a b hp c h).finite

theorem stalk_dimension :
    hdim u M z q c =
      reductionDim D c (image u M q) p z + torsionDim D c (image u M (q+1)) p z := by
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  have := finite_fibre u M z q a b hp c hc hf hM
  exact (stalk_exact u M z q a b hp c h).dimension

theorem no_jump_iff :
    let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
    hdim u M z q c = reductionDim D c (image u M q) p z ↔
      Function.Bijective (stalkMap u M z q a b hp c) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  have := (stalk_finite u M z q a b hp c h hc hf hM).2
  rw [stalk_dimension u M z q a b hp c h hc hf hM,Nat.add_eq_left,
    (stalk_exact u M z q a b hp c h).bijective_iff]
  exact Module.finrank_zero_iff

end Oka.Grauert.Parameter
