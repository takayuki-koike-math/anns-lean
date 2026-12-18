module

public import Oka.ProperBaseResolution
public import Oka.ProperBaseZero

/-! The successor comparison obtained from the two boundary maps with common kernel. -/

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

variable {n : ℕ} (e : Comparison σ c p n)
include h

theorem shift :
    ∃ u : source σ c p M (n+1) ≃+ target f p M (n+1), ∀ x,
      u (boundary σ c p (resolution_exact M) n x) =
        fibreBoundary f p (resolution_exact M) n (e.iso (resolution M).X₃ x) := by
  refine Serre.common_kernel (boundary σ c p (resolution_exact M) n).toAddMonoidHom
    ((fibreBoundary f p (resolution_exact M) n).comp
      (e.iso (resolution M).X₃).toAddMonoidHom) (left_onto σ c p M n)
    ((right_onto p M h n).comp (e.iso (resolution M).X₃).surjective) ?_
  intro x
  change boundary σ c p (resolution_exact M) n x = 0 ↔
    fibreBoundary f p (resolution_exact M) n (e.iso (resolution M).X₃ x) = 0
  rw [boundary_exact,fibreBoundary_exact]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨e.iso (resolution M).X₂ y,(e.natural (resolution M).g y).symm⟩
  rintro ⟨y,hy⟩
  obtain ⟨b,rfl⟩ := (e.iso (resolution M).X₂).surjective y
  exact ⟨b,(e.iso (resolution M).X₃).injective ((e.natural (resolution M).g b).trans hy)⟩

def succ : Comparison σ c p (n+1) where
  iso M := (shift σ c p M h e).choose
  natural {M N} a x := by
    obtain ⟨y,rfl⟩ := left_onto σ c p M n x
    have t : leftMap σ c p a (n+1) (boundary σ c p (resolution_exact M) n y) =
        boundary σ c p (resolution_exact N) n (leftMap σ c p (arrow a).τ₃ n y) :=
      boundary_natural σ c p (resolution_exact M) (resolution_exact N) n (arrow a) y
    rw [t,(shift σ c p N h e).choose_spec,(shift σ c p M h e).choose_spec,e.natural]
    exact fibreBoundary_natural f p (resolution_exact M) (resolution_exact N) n (arrow a) _
end Oka.Grauert.ProperBase
