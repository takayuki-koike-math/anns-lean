module

public import Oka.FibreBaseChange

/-! Numerical base change for the cohomology of the pullback sheaf on the fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.OnFibre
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
open Cartan Serre Parameter
variable (a : Atlas A) (b : Atlas B) (hp : ZeroOnlyAt D z p)
variable (c : ℂ →+* Coeff S ⊤) (reg : Regular u M z)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable [T2Space X]
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable [T1Space Y]
open ComplexStalk


abbrev fibreDim (p : Y) := dimension f p ((pull u.σ ⊤).comp c) (fibre u M z) q

include a hp in
theorem h_eq : fibreDim u M z q c p = hdim u M z q c := by
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  let _ := scalar u M z q c p
  exact (excision (over z u a hp M) ((pull u.σ ⊤).comp c) q).finrank_eq.symm

variable [LocallyCompactSpace X] [SecondCountableTopology X]
include a hp hc hf hM

theorem finite :
    let _ := scalar u M z q c p
    FiniteDimensional ℂ ((restrict f p (fibre u M z)).H q) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  let _ := scalar u M z q c p
  have := finite_fibre u M z q a b hp c hc hf hM
  exact Module.Finite.of_surjective _ (excision (over z u a hp M) ((pull u.σ ⊤).comp c) q).surjective

include reg in
theorem formula :
    fibreDim u M z q c p = reductionDim D c (Parameter.image u M q) p z +
      torsionDim D c (Parameter.image u M (q+1)) p z :=
  (h_eq u M z q a hp c).trans (stalk_dimension u M z q a b hp c reg hc hf hM)

end Oka.Grauert.OnFibre
