module

public import Oka.HyperLerayCriterion

/-! The local dimension of the composite never exceeds the largest dimension on its second-page diagonal, and equals it under pointwise separation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 176000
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

theorem leray_upper (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (n : ℕ) (w : Z) :
    ∃ i j : ℕ, i+j = n ∧
      z.moduleDim (((direct (Ringed.compose σ η)).rightDerived n).obj M) w ≤ z.moduleDim (((direct η).rightDerived i).obj (((direct σ).rightDerived j).obj M)) w := by
  by_cases h : w ∈ moduleSupport (((direct (Ringed.compose σ η)).rightDerived n).obj M)
  · let C := directLimit σ η M n
    have tn := z.stable_coherent.of_iso C.terminal.symm
      (a.leray_filtration b z m u p s t n _).1
    obtain ⟨j,⟨l,v⟩,_,dj⟩ := total_dimension C z.analytic.functions h
    obtain ⟨j,rfl⟩ : ∃ q : ℕ, j = q := ⟨j.toNat,by omega⟩
    let i : ℕ := n-j
    have e := grade_support C j
    rw [show (n : ℤ) - (j : ℤ) = i by omega,Locality.support_iso (directTerm σ η M i j)] at e
    have tg := z.stable_coherent.of_iso (directTerm σ η M i j).symm
      (a.leray_second b z m u p s t _)
    refine ⟨i,j,by omega,?_⟩
    rw [z.moduleDim_eq tn,z.moduleDim_eq tg,dj]
    exact localDim_mono _ (Eventually.of_forall fun _ g => e g)
  · refine ⟨n,0,rfl,?_⟩
    exact (show z.moduleDim _ _ = ⊥ from
      LocalDimension.stalkDim_off z.analytic.thick e h).le.trans bot_le

theorem leray_maximum (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ x ∈ moduleSupport M, ∀ y ∈ moduleSupport M, k (f x) = w → k (f y) = w →
      a.fibreModuleDim b m M x < (1 : ℕ) ∨ b.relativeDim z (σ := η) (f y) < (2 : ℕ))
    (n : ℕ) :
    IsGreatest {v : WithBot ℕ∞ | ∃ i j : ℕ, i+j = n ∧
        z.moduleDim (((direct η).rightDerived i).obj (((direct σ).rightDerived j).obj M)) w = v}
      (z.moduleDim (((direct (Ringed.compose σ η)).rightDerived n).obj M) w) := by
  constructor
  · obtain ⟨i,j,g,h⟩ := a.leray_upper b z m u p s t n w
    exact ⟨i,j,g,le_antisymm (a.leray_lower b z m u p s t l g) h⟩
  · rintro _ ⟨i,j,g,rfl⟩
    exact a.leray_lower b z m u p s t l g
end Oka.Grauert.Ringed.IsComplexSpace
