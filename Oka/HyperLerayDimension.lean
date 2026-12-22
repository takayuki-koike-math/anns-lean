module

public import Oka.HyperLimitDimension
public import Oka.HyperDirectCoherence

/-! A single point of the original support controls both fibre degrees and the drop in dimension on every Leray page. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 148000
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

theorem leray_support_bound (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M)
    {i j : ℕ} {U : Set Z} {w : Z} (v : U ⊆ moduleSupport (((directSequence σ η M).page 2).X (i,j)))
    (h : w ∈ U) :
    ∃ x ∈ moduleSupport M, k (f x) = w ∧ j ≤ a.fibreModuleDim b m M x ∧
      i ≤ b.fibreModuleDim z u (((direct σ).rightDerived j).obj M) (f x) ∧
      localDim z.analytic.functions U w + i + j ≤ a.moduleDim M x := by
  rw [Locality.support_iso (directTerm σ η M i j)] at v
  obtain ⟨x,hx,hk,hj,hi,hw⟩ := a.double_stalk b z m u p s t (i := i) (j := j) (v h)
  have g := z.stable_coherent.of_iso (directTerm σ η M i j).symm
    (a.leray_second b z m u p s t _)
  rw [z.moduleDim_eq g] at hw
  exact ⟨x,hx,hk,hj,hi,(add_le_add_left (add_le_add_left
    (localDim_mono _ (Eventually.of_forall fun _ e => v e)) _) _).trans hw⟩

theorem leray_dimension (p : ProperSupport (f ≫ k) M)
    (s : SeparatedOnSupport f M) (t : Coherent R M) (r : ℤ) (hr : 2 ≤ r)
    {i j : ℕ} {w : Z} (h : w ∈ moduleSupport (((directSequence σ η M).page r hr).X (i,j))) :
    ∃ x ∈ moduleSupport M, k (f x) = w ∧ j ≤ a.fibreModuleDim b m M x ∧
      i ≤ b.fibreModuleDim z u (((direct σ).rightDerived j).obj M) (f x) ∧
      z.moduleDim (((directSequence σ η M).page r hr).X (i,j)) w + i + j ≤ a.moduleDim M x := by
  rw [z.moduleDim_eq (a.leray_pages b z m u p s t r hr _)]
  exact a.leray_support_bound b z m u p s t (page_support _ r hr _) h
end Oka.Grauert.Ringed.IsComplexSpace
