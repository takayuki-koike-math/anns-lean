module

public import Oka.HyperLast
public import Oka.HyperBounds
public import Oka.GrauertDegreeZero

/-! Bottom and top terms for proper holomorphic direct image, with sharp identification of the extremal sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 158000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
open scoped ENat
open AnalyticDimension

omit [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] in
include a in
theorem coherent_cut (u : ℤ) (t : ∀ i, Coherent R (coh K i)) (i : ℤ) :
    Coherent R (coh (Hyper.cut K u).obj₁ i) := by
  rcases le_or_gt i u with e|e
  · exact coherent_via_iso (Hyper.leftIso K u i e) (t i)
  · let _ := cut_le K u
    exact coherent_zero a.analytic.coherent ((Hyper.cut K u).obj₁.isZero_homology_of_isLE u i e)

theorem hyper_bottom (u : ℤ) [K.IsGE u] :
    Nonempty ((derivedH (direct σ) u).obj K ≅ push σ (coh K u)) := by
  obtain ⟨e⟩ := Hyper.bottom (direct σ) K u
  exact ⟨e ≪≫ Grauert.zeroth σ _⟩

include a b m in
theorem hyper_top [T2Space X] (p : IsProperMap f) (u : ℤ) [K.IsLE u] (t : ∀ i, Coherent R (coh K i)) {d : ℕ}
    (l : ∀ x, a.relativeDim b (σ := σ) x ≤ d) :
    Nonempty ((derivedH (direct σ) (u+d)).obj K ≅ ((direct σ).rightDerived d).obj (coh K u)) := by
  let _ := cut_le K (u-1)
  exact Hyper.top (direct σ) K u d
    (a.hyper_vanishing b m _ p (u-1) (u+d) (a.coherent_cut K (u-1) t) l (by omega))
    (a.hyper_vanishing b m _ p (u-1) (u+d+1) (a.coherent_cut K (u-1) t) l (by omega))
end Oka.Grauert.Ringed.IsComplexSpace
