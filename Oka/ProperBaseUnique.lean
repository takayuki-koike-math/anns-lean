module

public import Oka.ProperBaseBoundary

/-! The normalization on sections and the boundary formula uniquely characterize proper base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable [T2Space X] (h : ProperAt f p)

/-- No choice in the extension to higher degrees.  It suffices to check the
germ formula and compatibility with the standard embedding into an injective. -/
theorem unique
    (t : ∀ (M : SheafOfModules.{0} R) (q : ℕ), source σ c p M q → target f p M q)
    (base : ∀ (M : SheafOfModules.{0} R) (U : Opens Y) (hu : p ∈ U) (s : Sec (push σ M) U),
      t M 0 (morph c p (Grauert.zeroth σ M).inv (germ c _ hu s)) =
        (Sheaf.H.equiv₀ (trace f p M) (isTerminalTop (α := Opens (Fiber f p)))).symm
          (restrict σ p M hu s))
    (step : ∀ (M : SheafOfModules.{0} R) (q : ℕ) (x : source σ c p (resolution M).X₃ q),
      t M (q+1) (boundary σ c p (resolution_exact M) q x) =
        fibreBoundary f p (resolution_exact M) q (t (resolution M).X₃ q x))
    (q : ℕ) (x : source σ c p M q) :
    t M q x = equiv σ c p M h q x := by
  induction q generalizing M with
  | zero =>
    obtain ⟨y,rfl⟩ := (StalkModule.ofIso c p (Grauert.zeroth σ M)).symm.surjective x
    obtain ⟨U,_,hu,s,rfl⟩ := repr y (show p ∈ (⊤ : Opens Y) from trivial)
    exact (base M U hu s).trans (germ_formula σ c p M h hu s).symm
  | succ q ih =>
    obtain ⟨y,rfl⟩ := left_onto σ c p M q x
    rw [step,resolution_formula,ih]
end Oka.Grauert.ProperBase
