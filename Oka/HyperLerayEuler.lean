module

public import Oka.HyperLerayTriangle
public import Oka.HyperQuadrantEuler

/-! Euler characteristic under a holomorphic map on compact support, with a finite bound from the dimension of the source sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 148000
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

theorem leray_weak (h : IsCompact (moduleSupport M)) (s : SeparatedOnSupport f M) (t : Coherent R M) (n : ℕ) :
    cohomDim d M n ≤ ∑ j ∈ Finset.range (n+1), cohomDim c (((direct σ).rightDerived j).obj M) (n-j) :=
  (leray_morse a b m h s t).weak n

theorem leray_euler (h : IsCompact (moduleSupport M)) (s : SeparatedOnSupport f M) (t : Coherent R M)
    {u : ℕ} (v : ∀ x, a.moduleDim M x ≤ u) :
    sheafChi d M = ∑ j ∈ Finset.range (u+1), (-1 : ℤ)^j * sheafChi c (((direct σ).rightDerived j).obj M) :=
  (leray_morse a b m h s t).total (u := u) (k := u)
    (fun _ _ e => leray_number_zero a b m h s t v (by omega))

theorem leray_characteristic (h : IsCompact (moduleSupport M)) (s : SeparatedOnSupport f M) (t : Coherent R M) :
    sheafChi d M = ∑ᶠ j : ℕ, (-1 : ℤ)^j * sheafChi c (((direct σ).rightDerived j).obj M) := by
  obtain ⟨u,v⟩ := a.compact_support_dim h
  exact (leray_morse a b m h s t).total_finsum (u := u) (k := u)
    (fun _ _ e => leray_number_zero a b m h s t (v Set.Subset.rfl t) (by omega))

theorem leray_chi [T2Space X] (h : IsCompact (moduleSupport M)) (t : Coherent R M) :
    sheafChi d M = ∑ᶠ j : ℕ, (-1 : ℤ)^j * sheafChi c (((direct σ).rightDerived j).obj M) :=
  leray_characteristic a b m h (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t
end Oka.Grauert.Hyper
