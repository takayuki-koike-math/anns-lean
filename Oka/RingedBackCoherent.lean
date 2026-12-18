module

public import Oka.RingedBackMatrix
public import Oka.SubspaceWindow

/-! Pullback preserves finite type and presentation, hence coherence if the new structure sheaf is coherent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule Stein.Thickening LocalRank Restriction
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable {A : Functions X} {B : Functions Y}
variable (T : Thickening R A) (D : Thickening S B)
open StalkRing
open scoped TensorProduct

include v T D c d in
theorem transport_presentation
    (l : ∀ x, Function.Bijective (IdealOver.tensor σ c d x v T D))
    (h : Presented M) : Presented N := by
  intro x
  obtain ⟨U,V,i,hv,I,J,fI,fJ,s,t,hs,ht⟩ := h (f x)
  exact ⟨pre f U, pre f V, pre_le f i, hv, I, J, fI, fJ, columnsOver σ v s,
    matrixOver σ t, generates_over σ c d v T D hs (fun y _ => (l y).2),
    relators_over σ c d v T D hs ht (fun y _ => (l y).1)⟩

include T D c d

theorem back_presented (h : Presented M) : Presented ((back σ).obj M) :=
  transport_presentation σ c d (unit σ M) T D (fun x => unit_tensor σ c d x M T D) h

theorem back_finite (h : M.IsFiniteType) : ((back σ).obj M).IsFiniteType := by
  apply finite_of
  intro x
  obtain ⟨U,hu,I,fI,s,k⟩ := generating h (f x)
  exact ⟨pre f U,hu,I,fI,columnsOver σ (unit σ M) s,
    generates_over σ c d (unit σ M) T D k (fun y _ => (unit_tensor σ c d y M T D).2)⟩

theorem back_coherent (h : Coherent S M) (hr : Coherent R (SheafOfModules.unit R)) :
    Coherent R ((back σ).obj M) :=
  (back_presented σ c d T D (presented h)).coherent hr
end Oka.Grauert.Ringed
