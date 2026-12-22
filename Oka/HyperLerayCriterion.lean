module

public import Oka.HyperLerayDisjoint

/-! Under the mixed fibre condition at a single base point, all second-page supports survive in the composite. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 181000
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
open AnalyticDimension
include a b z m u
variable {d₁ : ℕ} {w : Z}
open scoped Topology

theorem leray_germ (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ x ∈ moduleSupport M, ∀ y ∈ moduleSupport M, k (f x) = w → k (f y) = w →
      a.fibreModuleDim b m M x < (1 : ℕ) ∨ b.relativeDim z (σ := η) (f y) < (2 : ℕ))
    {i j n : ℕ} (g : i+j = n) :
    ∀ᶠ y in 𝓝 w, y ∈ moduleSupport (((direct η).rightDerived i).obj (((direct σ).rightDerived j).obj M)) →
      y ∈ moduleSupport (((direct (Ringed.compose σ η)).rightDerived n).obj M) := by
  by_cases h : w ∈ moduleSupport (((direct η).rightDerived i).obj (((direct σ).rightDerived j).obj M))
  · rw [← Locality.support_iso (directTerm σ η M i j)] at h ⊢
    have e := a.leray_isolated b z m u p s t l h
    have d : (n : ℤ) - j = i := by omega
    rw [← d] at e ⊢
    exact survival (directLimit σ η M n) e
  · exact ((support_closed _).isOpen_compl.eventually_mem h).mono fun _ e v => (e v).elim

theorem leray_criterion (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ x ∈ moduleSupport M, ∀ y ∈ moduleSupport M, k (f x) = w → k (f y) = w →
      a.fibreModuleDim b m M x < (1 : ℕ) ∨ b.relativeDim z (σ := η) (f y) < (2 : ℕ))
    (n : ℕ) :
    w ∈ moduleSupport (((direct (Ringed.compose σ η)).rightDerived n).obj M) ↔
      ∃ i j : ℕ, i+j = n ∧ w ∈ moduleSupport (((direct η).rightDerived i).obj (((direct σ).rightDerived j).obj M)) := by
  constructor
  · intro h
    obtain ⟨i,j,e,_,g,_⟩ := a.leray_jump b z m u p s t h
    exact ⟨i,j,e,g⟩
  · rintro ⟨i,j,e,g⟩
    exact (a.leray_germ b z m u p s t l e).self_of_nhds g

theorem leray_lower (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ x ∈ moduleSupport M, ∀ y ∈ moduleSupport M, k (f x) = w → k (f y) = w →
      a.fibreModuleDim b m M x < (1 : ℕ) ∨ b.relativeDim z (σ := η) (f y) < (2 : ℕ))
    {i j n : ℕ} (g : i+j = n) :
    z.moduleDim (((direct η).rightDerived i).obj (((direct σ).rightDerived j).obj M)) w ≤ z.moduleDim (((direct (Ringed.compose σ η)).rightDerived n).obj M) w := by
  have tn := z.stable_coherent.of_iso (directLimit σ η M n).terminal.symm
    (a.leray_filtration b z m u p s t n _).1
  have tg := z.stable_coherent.of_iso (directTerm σ η M i j).symm
    (a.leray_second b z m u p s t _)
  rw [z.moduleDim_eq tn,z.moduleDim_eq tg]
  exact localDim_mono _ (a.leray_germ b z m u p s t l g)
end Oka.Grauert.Ringed.IsComplexSpace
