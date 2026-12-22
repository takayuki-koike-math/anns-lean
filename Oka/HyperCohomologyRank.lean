module

public import Oka.HyperSections
public import Oka.HyperSpectralMorse
public import Oka.HyperNaturalMorse

/-! Cohomology dimensions in the scalar convention used for coherent sheaves, including the zero and high-degree cases. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 118000
open scoped Topology
universe w w'
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {d : ℂ →+* Coeff R ⊤} {M N : SheafOfModules.{0} R}
attribute [local instance] DerivedSections.additive
variable (a : IsComplexSpace R d)
open scoped ENat

def cohomDim (d : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) (i : ℕ) : ℕ :=
  Numeric.size (ModuleCat.restrictScalars.{0} d) ((derived R ⊤ i).obj M)

theorem cohomDim_eq (d : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) (i : ℕ) :
    let _ := complexModule d M i
    cohomDim d M i = Module.finrank ℂ ((under M).H i) :=
  let _ := complexModule d M i
  (ordinary d M i).finrank_eq

theorem cohomDim_zero (d : ℂ →+* Coeff R ⊤) (h : IsZero M) (i : ℕ) :
    cohomDim d M i = 0 := by
  let _ := Horseshoe.derived_additive (ev R ⊤) i
  exact Numeric.size_zero _ ((derived R ⊤ i).map_isZero h)

include a in
theorem cohomDim_vanish (h : IsCompact (moduleSupport M))
    (s : (moduleSupport M).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z))) (t : Coherent R M)
    {u i : ℕ} (l : ∀ x, a.moduleDim M x ≤ u) (e : u < i) : cohomDim d M i = 0 := by
  let _ := complexModule d M i
  let _ : Subsingleton ((under M).H i) := a.compact_vanishing h s t l e
  rw [cohomDim_eq]
  exact Module.finrank_zero_of_subsingleton
end Oka.Grauert.Hyper
