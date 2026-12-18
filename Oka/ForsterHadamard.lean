module

public import Oka.ForsterDerivative
public import Oka.Hadamard

/-! The coefficients in Hadamard division evaluate to the first partial derivatives. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace First
variable {I : Type} [Fintype I] {p : I → ℂ} {f : (I → ℂ) → ℂ}

theorem coefficient (hf : AnalyticAt ℂ f p)
    (c : I → (I → ℂ) → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (e : ∀ x, f x - f p = ∑ i, c i x * (x i - p i)) (i : I) :
    c i p = fderiv ℂ f p (Pi.single i 1) := by
  let v : I → ℂ := Pi.single i 1
  let g := fun t : ℂ => p + t • v
  have h : HasDerivAt g v 0 := by
    simpa [g] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add p
  have hg : g 0 = p := by simp [g]
  have he : (fun t => f (g t) - f p) = fun t => c i (g t) * t := by
    funext t
    rw [e,Finset.sum_eq_single i]
    · simp [g,v]
    · intro j _ hj
      simp [g,v,Pi.single_eq_of_ne hj]
    · simp
  have hd : HasDerivAt (fun t => f (g t) - f p) (fderiv ℂ f p v) 0 := by
    have hh : HasFDerivAt f (fderiv ℂ f p) (g 0) := hg.symm ▸ hf.differentiableAt.hasFDerivAt
    exact (hh.comp_hasDerivAt (0 : ℂ) h).sub_const _
  have hd' : HasDerivAt (fun t => c i (g t) * t) (c i p) 0 := by
    have hc' : DifferentiableAt ℂ (c i) (g 0) := by rw [hg]; exact (hc i).differentiableAt
    simpa [Function.comp_def,hg] using
      ((hc'.comp _ h.differentiableAt).hasDerivAt.fun_mul (hasDerivAt_id' (0 : ℂ)))
  rw [he] at hd
  exact hd'.unique hd

theorem hadamard (hf : AnalyticAt ℂ f p) :
    ∃ c : I → (I → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (c i) p) ∧
      (∀ x, f x - f p = ∑ i, c i x * (x i - p i)) ∧
      ∀ i, c i p = fderiv ℂ f p (Pi.single i 1) := by
  obtain ⟨c,h,e⟩ := Cartan.hadamard (ContinuousLinearEquiv.refl ℂ (I → ℂ)) hf
  exact ⟨c,h,e,coefficient hf c h e⟩

end First
end Oka.Grauert.Forster
