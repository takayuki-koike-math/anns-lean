module

public import Oka.HyperLerayJump
public import Oka.HyperSurvival

/-! If two candidate endpoints meet at the base, the same composite fibre contains witnesses for both degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 152000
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

theorem leray_point (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    {w : Z} {i j : ℤ} (h : w ∈ moduleSupport (((directSequence σ η M).page 2).X (i,j))) :
    0 ≤ i ∧ 0 ≤ j ∧ ∃ x ∈ moduleSupport M, k (f x) = w ∧
      j.toNat ≤ a.fibreModuleDim b m M x ∧ i.toNat ≤ b.relativeDim z (σ := η) (f x) := by
  by_cases v : i < 0 ∨ j < 0
  · rw [Leray.zero_support.mp (first_quadrant (direct σ) (direct η) M 2 i j le_rfl v)] at h
    exact h.elim
  obtain ⟨i,rfl⟩ : ∃ q : ℕ, i = q := ⟨i.toNat,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ q : ℕ, j = q := ⟨j.toNat,by omega⟩
  obtain ⟨x,hx,e,hj,hi,_⟩ := a.leray_dimension b z m u p s t 2 le_rfl (i := i) (j := j) h
  let _ := b.analytic.locallyCompact
  have pf : ProperSupport f M := proper_first (g := k) p
  have tc := a.grauert_on_support b m pf s t j
  simp only [Int.toNat_natCast]
  exact ⟨by omega,by omega,x,hx,e,hj,hi.trans (b.fibreModule_le z u tc _)⟩

theorem leray_spread (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    {w : Z} {i j r : ℤ} (h : w ∈ moduleSupport (((directSequence σ η M).page 2).X (i,j)))
    (v : w ∈ moduleSupport (((directSequence σ η M).page 2).X (i+r,j+1-r))) :
    ∃ x ∈ moduleSupport M, ∃ y ∈ moduleSupport M, k (f x) = w ∧ k (f y) = w ∧
      (r-1).toNat ≤ a.fibreModuleDim b m M x ∧ r.toNat ≤ b.relativeDim z (σ := η) (f y) := by
  obtain ⟨g,_,x,hx,e,hj,_⟩ := a.leray_point b z m u p s t h
  obtain ⟨_,l,y,hy,d,_,hi⟩ := a.leray_point b z m u p s t v
  exact ⟨x,hx,y,hy,e,d,(Nat.cast_le.mpr (by omega)).trans hj,
    (Nat.cast_le.mpr (by omega)).trans hi⟩
end Oka.Grauert.Ringed.IsComplexSpace
