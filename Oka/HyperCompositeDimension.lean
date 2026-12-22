module

public import Oka.HyperFibreSupport
public import Oka.HyperProperDegree

/-! Two-stage estimates using dimension on the support and its image alone. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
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
variable [T2Space Y] {M : SheafOfModules.{0} R}
open scoped ENat
variable {d₁ d₂ : ℕ}

include a b z m u

theorem double_stalk (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M) {i j : ℕ} {w : Z}
    (h : w ∈ moduleSupport (((direct η).rightDerived i).obj (((direct σ).rightDerived j).obj M))) :
    ∃ x ∈ moduleSupport M, k (f x) = w ∧ j ≤ a.fibreModuleDim b m M x ∧
      i ≤ b.fibreModuleDim z u (((direct σ).rightDerived j).obj M) (f x) ∧
      z.moduleDim (((direct η).rightDerived i).obj (((direct σ).rightDerived j).obj M)) w + i + j ≤ a.moduleDim M x := by
  let _ := b.analytic.locallyCompact
  have pf : ProperSupport f M := proper_first (g := k) p
  have pg : ProperSupport k (((direct σ).rightDerived j).obj M) :=
    closed_restrict (proper_second (f := f) (g := k) p)
      (support_closed _) (support_direct σ pf j)
  have tj := a.grauert_on_support b m pf s t j
  obtain ⟨y,hy,v,hw⟩ := b.stalk_bound_at z u pg
    (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) tj h
  obtain ⟨x,rfl,l,g⟩ := a.stalk_bound_at b m pf s t (b.mem_of_fibre z u tj v)
  exact ⟨x,a.mem_of_fibre b m t l,hy,l,v,(add_le_add_left hw _).trans g⟩

theorem double_vanish (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M) (l : ∀ y ∈ f '' moduleSupport M, b.relativeDim z (σ := η) y ≤ d₂)
    {i : ℕ} (e : d₂ < i) (j : ℕ) :
    IsZero (((direct η).rightDerived i).obj (((direct σ).rightDerived j).obj M)) := by
  let _ := b.analytic.locallyCompact
  have pf : ProperSupport f M := proper_first (g := k) p
  have pg : ProperSupport k (((direct σ).rightDerived j).obj M) :=
    closed_restrict (proper_second (f := f) (g := k) p)
      (support_closed _) (support_direct σ pf j)
  exact b.vanish_support z u pg (fun _ _ _ _ _ h => disjoint_nhds_nhds.mpr h)
    (a.grauert_on_support b m pf s t j) (fun y h => l y (support_direct σ pf j h)) e
end Oka.Grauert.Ringed.IsComplexSpace
