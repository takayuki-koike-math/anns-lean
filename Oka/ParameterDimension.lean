module

public import Oka.ParameterLinear
public import Oka.ParameterCoherence
public import Oka.SerreSupport

/-! Finite-dimensional base change including the jump contributed by torsion, assuming properness only on the support. -/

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


include hc in
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem pull_scalars :
    (T.map ⊤).comp ((pull u.σ ⊤).comp c) = a.scalars := by
  rw [← Map.scalars g a b,← hc]
  ext r
  exact u.square ⊤ (c r)

include a hp hc hf hM in
theorem finite_fibre :
    let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
    FiniteDimensional ℂ ((under (fibre u M z)).H q) :=
  cartan_serre_support_thickening T a _ (pull_scalars u a b c hc)
    (compact u M z a hf hp) (fibre_coherent u M z hM) q

variable [T1Space Y]
include a hp hc hf hM h

theorem finite_terms :
    let _ := sectionsModule c (leftTerm u M z q)
    let _ := sectionsModule c (rightTerm u M z q)
    FiniteDimensional ℂ (Sec (leftTerm u M z q) ⊤) ∧
    FiniteDimensional ℂ (Sec (rightTerm u M z q) ⊤) := by
  let _ := sectionsModule c (leftTerm u M z q)
  let _ := sectionsModule c (rightTerm u M z q)
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  have := finite_fibre u M z q a b hp c hc hf hM
  exact (exact_linear u M z q a b hp c h).finite

theorem dimension :
    let _ := sectionsModule c (leftTerm u M z q)
    let _ := sectionsModule c (rightTerm u M z q)
    let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
    Module.finrank ℂ ((under (fibre u M z)).H q) =
      Module.finrank ℂ (Sec (leftTerm u M z q) ⊤) +
      Module.finrank ℂ (Sec (rightTerm u M z q) ⊤) := by
  let _ := sectionsModule c (leftTerm u M z q)
  let _ := sectionsModule c (rightTerm u M z q)
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  have := finite_fibre u M z q a b hp c hc hf hM
  exact (exact_linear u M z q a b hp c h).dimension

end Oka.Grauert.Parameter
