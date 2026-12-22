module

public import Oka.HyperLeraySpread

/-! Degeneration with bounds that can alternate from one composite fibre to another. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 160000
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

theorem leray_separate (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ x ∈ moduleSupport M, ∀ y ∈ moduleSupport M, k (f x) = w → k (f y) = w →
      a.fibreModuleDim b m M x < (d₁+1 : ℕ) ∨ b.relativeDim z (σ := η) (f y) < (d₁+2 : ℕ))
    {i j r : ℤ} (e : (d₁ : ℤ)+2 ≤ r) (h : w ∈ moduleSupport (((directSequence σ η M).page 2).X (i,j)))
    (v : w ∈ moduleSupport (((directSequence σ η M).page 2).X (i+r,j+1-r))) : False := by
  obtain ⟨x,hx,y,hy,hk,hg,u₁,u₂⟩ := a.leray_spread b z m u p s t h v
  rcases l x hx y hy hk hg with g|g
  · exact (not_le.mpr g) ((Nat.cast_le.mpr (by omega)).trans u₁)
  · exact (not_le.mpr g) ((Nat.cast_le.mpr (by omega)).trans u₂)

theorem leray_mixed (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ x ∈ moduleSupport M, ∀ y ∈ moduleSupport M, k (f x) = k (f y) →
      a.fibreModuleDim b m M x < (d₁+1 : ℕ) ∨ b.relativeDim z (σ := η) (f y) < (d₁+2 : ℕ)) :
    Pages.Degenerates (directSequence σ η M) ((d₁ : ℤ)+2) := by
  apply disjoint_degeneration
  intro i j r _ e
  exact Set.disjoint_left.mpr fun _ h v => a.leray_separate b z m u p s t
    (fun x hx y hy e₁ e₂ => l x hx y hy (e₁.trans e₂.symm)) e h v

theorem leray_isolated (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ x ∈ moduleSupport M, ∀ y ∈ moduleSupport M, k (f x) = w → k (f y) = w →
      a.fibreModuleDim b m M x < (1 : ℕ) ∨ b.relativeDim z (σ := η) (f y) < (2 : ℕ))
    {i j : ℤ} (h : w ∈ moduleSupport (((directSequence σ η M).page 2).X (i,j))) :
    IsolatedAt (directSequence σ η M) i j w := by
  intro r hr
  constructor
  · intro v
    apply a.leray_separate b z m u p s t (d₁ := 0) l (r := r) (by omega) v
    rw [sub_add_cancel,show j+r-1+1-r = j by omega]
    exact h
  · exact fun v => a.leray_separate b z m u p s t (d₁ := 0) l (r := r) (by omega) h v
end Oka.Grauert.Ringed.IsComplexSpace
