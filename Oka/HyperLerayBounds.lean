module

public import Oka.HyperCompositeDimension
public import Oka.HyperDirectCoherence
public import Oka.HyperTwoColumns

/-! Degeneration bounds for Leray, including non-reduced and singular complex spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 147000
universe w w' w''
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {Z : Type} [TopologicalSpace Z]
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {k : TopCat.of Y ⟶ TopCat.of Z} {η : Arrow S L k}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤} {e : ℂ →+* Coeff L ⊤}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (z : IsComplexSpace L e)
variable (m : ComplexMap σ d c) (u : ComplexMap η c e)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable [HasDerivedCategory.{w''} (SheafOfModules.{0} L)]
variable [T2Space Y] {M : SheafOfModules.{0} R}
open scoped ENat
variable {d₁ d₂ : ℕ}

include a b z m u

theorem leray_columns (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ y ∈ f '' moduleSupport M, b.relativeDim z (σ := η) y ≤ d₂) (i j : ℤ) (v : i < 0 ∨ (d₂ : ℤ) < i) :
    IsZero (((directSequence σ η M).page 2).X (i,j)) := by
  by_cases h : i < 0 ∨ j < 0
  · exact first_quadrant (direct σ) (direct η) M _ i j le_rfl h
  obtain ⟨i,rfl⟩ : ∃ v : ℕ, i = (v : ℤ) := ⟨i.toNat,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ v : ℕ, j = (v : ℤ) := ⟨j.toNat,by omega⟩
  exact (a.double_vanish b z m u p s t l (show d₂ < i by omega) j).of_iso (directTerm σ η M i j)

omit z u in
theorem leray_rows (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ x ∈ moduleSupport M, a.relativeDim b (σ := σ) x ≤ d₁) (i j : ℤ) (v : j < 0 ∨ (d₁ : ℤ) < j) :
    IsZero (((directSequence σ η M).page 2).X (i,j)) := by
  by_cases h : i < 0 ∨ j < 0
  · exact first_quadrant (direct σ) (direct η) M _ i j le_rfl h
  obtain ⟨i,rfl⟩ : ∃ v : ℕ, i = (v : ℤ) := ⟨i.toNat,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ v : ℕ, j = (v : ℤ) := ⟨j.toNat,by omega⟩
  let _ := b.analytic.locallyCompact
  have pf : ProperSupport f M := proper_first (g := k) p
  let _ := Horseshoe.derived_additive (direct η) i
  exact (((direct η).rightDerived i).map_isZero
    (a.vanish_support b m pf s t l (show d₁ < j by omega))).of_iso (directTerm σ η M i j)

theorem leray_outer (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ y ∈ f '' moduleSupport M, b.relativeDim z (σ := η) y ≤ d₂) :
    Pages.Degenerates (directSequence σ η M) (max 2 (d₂+1)) :=
  Pages.columns _ (l := 0) (u := d₂) (by omega) (a.leray_columns b z m u p s t l)

omit z u in
theorem leray_inner (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ x ∈ moduleSupport M, a.relativeDim b (σ := σ) x ≤ d₁) :
    Pages.Degenerates (directSequence σ η M) (d₁+2) :=
  Pages.rows _ (l := 0) (u := d₁) (by omega) (a.leray_rows b m p s t l)
end Oka.Grauert.Ringed.IsComplexSpace
