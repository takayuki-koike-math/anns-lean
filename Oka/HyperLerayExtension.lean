module

public import Oka.HyperLerayBounds
public import Oka.HyperDirectFive

/-! When the outer morphism has relative dimension at most one on the image of the support, each positive higher direct image lies in a short exact sequence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 136000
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

include a b z m u in
def leray_extension (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ y ∈ f '' moduleSupport M, b.relativeDim z (σ := η) y ≤ (1 : ℕ)) (n : ℕ) :
    ShortRow (((direct η).rightDerived 1).obj (((direct σ).rightDerived n).obj M))
      (((direct (Ringed.compose σ η)).rightDerived (n+1)).obj M)
      (push η (((direct σ).rightDerived (n+1)).obj M)) := by
  have e : ∀ i j : ℤ, i < 0 ∨ 1 < i →
      IsZero (((directSequence σ η M).page 2).X (i,j)) :=
    a.leray_columns b z m u p s t l
  let w := Pages.twoColumns (directLimit σ η M (n+1)) e
  have d : ((n+1 : ℕ) : ℤ) - 1 = n := by omega
  let v := eqToIso (congrArg (fun j : ℤ => ((directSequence σ η M).page 2).X (1,j)) d)
  exact w.transport (v ≪≫ directTerm σ η M 1 n) (Iso.refl _)
    (vertical (direct σ) (direct η) M (directZero η) (n+1))
end Oka.Grauert.Ringed.IsComplexSpace
