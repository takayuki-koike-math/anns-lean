module

public import Oka.SupportTraceZero

/-! Dimension shift in the class of modules on whose support the given map is proper. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable [T2Space X] (h : ProperSupport f M)
variable (d : ℂ →+* Coeff R ⊤)

variable {n : ℕ} (e : Comparison σ c p n)
include h in
theorem shift :
    ∃ v : source σ c p M (n+1) ≃+ target f p M (n+1), ∀ x,
      v (boundary σ c p (Godement.row_exact d M) n x) =
        fibreBoundary f p (Godement.row_exact d M) n
          (e.iso (Godement.row d M).X₃ (Godement.proper_right d h) x) := by
  let C := Godement.row d M
  have hr := Godement.proper_right d h
  have hm := Godement.proper_middle d h
  refine Serre.common_kernel (boundary σ c p (Godement.row_exact d M) n).toAddMonoidHom
    ((fibreBoundary f p (Godement.row_exact d M) n).comp
      (e.iso C.X₃ hr).toAddMonoidHom) (Godement.shift_onto σ c p M d n)
    ((shift_onto p M h d n).comp (e.iso C.X₃ hr).surjective) ?_
  intro x
  change boundary σ c p (Godement.row_exact d M) n x = 0 ↔
    fibreBoundary f p (Godement.row_exact d M) n (e.iso C.X₃ hr x) = 0
  rw [boundary_exact,fibreBoundary_exact]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨e.iso C.X₂ hm y,(e.natural hm hr C.g y).symm⟩
  rintro ⟨y,hy⟩
  obtain ⟨b,rfl⟩ := (e.iso C.X₂ hm).surjective y
  exact ⟨b,(e.iso C.X₃ hr).injective ((e.natural hm hr C.g b).trans hy)⟩

def succ : Comparison σ c p (n+1) where
  iso M h := (shift σ c p M h d e).choose
  natural {M N} h k a x := by
    obtain ⟨y,rfl⟩ := Godement.shift_onto σ c p M d n x
    have t : leftMap σ c p a (n+1) (boundary σ c p (Godement.row_exact d M) n y) =
        boundary σ c p (Godement.row_exact d N) n (leftMap σ c p (Godement.arrow d a).τ₃ n y) :=
      boundary_natural σ c p (Godement.row_exact d M) (Godement.row_exact d N) n (Godement.arrow d a) y
    rw [t,(shift σ c p N k d e).choose_spec,(shift σ c p M h d e).choose_spec,
      e.natural (Godement.proper_right d h) (Godement.proper_right d k)]
    exact fibreBoundary_natural f p (Godement.row_exact d M) (Godement.row_exact d N)
      n (Godement.arrow d a) _
end Oka.Grauert.SupportTrace
