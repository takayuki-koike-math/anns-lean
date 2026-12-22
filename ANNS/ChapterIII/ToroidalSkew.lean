module

public import ANNS.ChapterIII.ToroidalThree
public import ANNS.ChapterIII.ToroidalObstruction

/-! # ANNS III.2.202. Removing the constant skew differences of three logarithms by linear forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

variable {Γ : Type} [AddCommGroup Γ] {p : Γ →+ E}

def skew (P Q : E) (f g : E → ℂ) (x : E) := f (x+Q) - f x - (g (x+P) - g x)

theorem Factor.constant_skew (F : Factor p) {i j : Γ} (hf : Holomorphic f) (hg : Holomorphic g)
    (e : ∀ x,Complex.exp (f x) = F.value i x) (h : ∀ x,Complex.exp (g x) = F.value j x)
    (x : E) : skew (p i) (p j) f g x = skew (p i) (p j) f g 0 := by
  have he (y : E) : Complex.exp (f (y+p j) + g y) = Complex.exp (g (y+p i) + f y) := by
    rw [Complex.exp_add,Complex.exp_add,e,h,h,e,F.comm]
  have q := log_diff ((hf.translated _).add hg) ((hg.translated _).add hf) he x
  unfold skew
  linear_combination q

theorem subtract_linear {P Q : E} (h : ∀ x,skew P Q f g x = skew P Q f g 0)
    {L M : Lin} (e : L Q - M P = skew P Q f g 0) :
    Compatible P Q (fun x => f x - L x) (fun x => g x - M x) := by
  intro x
  have t := (h x).trans e.symm
  unfold skew at t
  simp only [map_add]
  linear_combination t

variable {b : E → ℂ} {R : E}

theorem closed_triple
    (h : ∀ x,skew p₁ p₂ f g x = skew p₁ p₂ f g 0)
    (i : ∀ x,skew p₁ R f b x = skew p₁ R f b 0)
    (j : ∀ x,skew p₂ R g b x = skew p₂ R g b 0) :
    ∃ L M N : Lin,
      Compatible p₁ p₂ (fun x => f x - L x) (fun x => g x - M x) ∧
      Compatible p₁ R (fun x => f x - L x) (fun x => b x - N x) ∧
      Compatible p₂ R (fun x => g x - M x) (fun x => b x - N x) := by
  let M := interpolate (-skew p₁ p₂ f g 0) 0
  let N := interpolate (-skew p₁ R f b 0) (M R - skew p₂ R g b 0)
  refine ⟨0,M,N,subtract_linear h ?_,subtract_linear i ?_,subtract_linear j ?_⟩
  · simp [M]
  · simp [N]
  rw [show N p₂ = M R - skew p₂ R g b 0 from interpolate₂ _ _,sub_sub_cancel]

end ANNS.ChapterIII.Kazama.Toroidal
