module

public import Oka.HyperLerayMorse
public import Oka.HyperFibreSupport

/-! The second page of the absolute Leray sequence vanishes above the dimension of the original support, even if the base is larger. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 158000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c)
variable (m : ComplexMap σ d c)
variable [T2Space Y] {M : SheafOfModules.{0} R}
attribute [local instance] DerivedSections.additive HasDerivedCategory.standard
open scoped Topology ENat
include a b m

theorem leray_triangle (h : IsCompact (moduleSupport M)) (s : SeparatedOnSupport f M) (t : Coherent R M)
    {u : ℕ} (v : ∀ x, a.moduleDim M x ≤ u) {i j : ℕ} (e : u < i+j) :
    Subsingleton ((under (((direct σ).rightDerived j).obj M)).H i) := by
  let _ := b.analytic.locallyCompact
  have p := properSupport_of_compact f h
  by_cases w : u < j
  · have z := a.vanish b m p s t (fun x => (a.fibre_le_module b m t x).trans (v x)) w
    let _ := Horseshoe.derived_additive (ev S ⊤) i
    exact (DerivedSections.zero_iff _ _).mp ((derived S ⊤ i).map_isZero z)
  have g := a.dimension_bound b m p s t j (n := u-j)
    (fun x => (v x).trans (Nat.cast_le.mpr (by omega)))
  exact b.compact_vanishing (image_compact_sheaf σ h j)
    (fun _ _ _ _ e => disjoint_nhds_nhds.mpr e)
    (a.grauert_on_support b m p s t j) g (by omega)

theorem leray_number_zero (h : IsCompact (moduleSupport M)) (s : SeparatedOnSupport f M) (t : Coherent R M)
    {u : ℕ} (v : ∀ x, a.moduleDim M x ≤ u) {i j : ℕ} (e : u < i+j) :
    cohomDim c (((direct σ).rightDerived j).obj M) i = 0 := by
  let _ := complexModule c (((direct σ).rightDerived j).obj M) i
  let _ := leray_triangle a b m h s t v e
  rw [cohomDim_eq]
  exact Module.finrank_zero_of_subsingleton
end Oka.Grauert.Hyper
