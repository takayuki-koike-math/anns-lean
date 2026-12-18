module

public import Oka.CurveFiniteMap
public import Oka.CurveThickEuler

/-! Multiplicity of a one-point fibre, computed as ordinary zeroth cohomology of the scheme-theoretic fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (d : Coordinate A) (c : Coordinate B) (g : Map A B f)


open Serre ComplexStalk Cartan

abbrev jetDim (M : SheafOfModules.{0} A.R) (z : Coeff A.R ⊤)
    (r : ℂ →+* Coeff A.R ⊤) :=
  let _ := complexModule r (modBy (unthick A) M z) 0
  Module.finrank ℂ ((under (modBy (unthick A) M z)).H 0)

theorem jets (M : SheafOfModules.{0} A.R) (x : X) (n : ℕ) :
    jetDim M (d.parameter x ^ n) d.atlas.scalars = powerSize d M x n := by
  let _ := d.model.embedding.t2Space
  let z := d.parameter x ^ n
  let F := modBy (unthick A) M z
  let _ := complexModule d.atlas.scalars F 0
  let _ := sectionsModule d.atlas.scalars F
  let e := quotientSections d.atlas.scalars x (times (unthick A) M z)
    (at_mod z d.atlas ((d.only x).power n) M)
  unfold powerSize
  rw [← mult_pow]
  exact (e.trans (zeroEquiv d.atlas.scalars F)).finrank_eq.symm

theorem multiplicity (x : X) (n : ℕ) :
    jetDim (SheafOfModules.unit A.R) (d.parameter x ^ n) d.atlas.scalars = n := by
  let _ := d.model.embedding.t2Space
  let _ := d.embedding.locallyCompactSpace
  let _ := d.model.embedding.secondCountableTopology
  rw [jets,free_growth d (Atlas.coherent d.atlas)
    (show FreeNear (SheafOfModules.unit A.R) x 1 from
      ⟨⊤,trivial,Unit,inferInstance,basisOne A,Fintype.card_unit,one_frame⟩),mul_one]

theorem ramification (x : X) (p : Y) (n : ℕ)
    (he : pull g.ringMap ⊤ (c.parameter p) = d.parameter x ^ n) :
    numbers c (liftReduced g) (SheafOfModules.unit A.R) 0 p = n := by
  change jetDim (SheafOfModules.unit A.R) (pull g.ringMap ⊤ (c.parameter p))
    ((pull g.ringMap ⊤).comp c.atlas.scalars) = n
  rw [Map.scalars g d.atlas c.atlas,he,multiplicity]

end Oka.Grauert.Curve
