module

public import Oka.HyperLerayDimension

/-! A surviving bidegree explains every nonzero stalk of the composite, with simultaneous fibre and local dimension bounds. -/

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

theorem leray_jump (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    {n : ℕ} {w : Z} (h : w ∈ moduleSupport (((direct (Ringed.compose σ η)).rightDerived n).obj M)) :
    ∃ i j : ℕ, i+j = n ∧ w ∈ moduleSupport ((directLimit σ η M n).gr j) ∧
      w ∈ moduleSupport (((direct η).rightDerived i).obj (((direct σ).rightDerived j).obj M)) ∧
      ∃ x ∈ moduleSupport M, k (f x) = w ∧ j ≤ a.fibreModuleDim b m M x ∧
      i ≤ b.fibreModuleDim z u (((direct σ).rightDerived j).obj M) (f x) ∧
      z.moduleDim (((direct (Ringed.compose σ η)).rightDerived n).obj M) w + n ≤ a.moduleDim M x := by
  let C := directLimit σ η M n
  have tn := z.stable_coherent.of_iso C.terminal.symm
    (a.leray_filtration b z m u p s t n _).1
  rw [z.moduleDim_eq tn]
  obtain ⟨j,⟨l,v⟩,hj,dj⟩ := total_dimension C z.analytic.functions h
  obtain ⟨j,rfl⟩ : ∃ q : ℕ, j = q := ⟨j.toNat,by omega⟩
  let i : ℕ := n-j
  have hi : i+j = n := by omega
  have e := grade_support C j
  rw [show (n : ℤ) - (j : ℤ) = i by omega] at e
  obtain ⟨x,hx,hk,lj,li,g⟩ := a.leray_support_bound b z m u p s t (i := i) (j := j) e hj
  rw [Locality.support_iso (directTerm σ η M i j)] at e
  refine ⟨i,j,hi,hj,e hj,x,hx,hk,lj,li,?_⟩
  rw [dj]
  rw [add_assoc,← Nat.cast_add,hi] at g
  exact g
end Oka.Grauert.Ringed.IsComplexSpace
