module

public import ANNS.ChapterI.LocalConnectionSmoothChange
public import ANNS.ChapterI.BundleLocalDbarRegularity

/-! # Smooth representatives in genuine nontrivial bundle coordinates

The local L2 section is the previously defined geometric bundle class. In
every actual chart and trivialization, a smooth weak connection equation
gives smooth a.e. representatives of all coordinates on the whole chart.
This does not by itself construct a global intrinsic weak connection or the
global smooth section obtained by gluing these coordinate representatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Bundle
open scoped ContDiff

namespace ANNS.SmoothBundle.CoordinateCover
open WeakWirtinger

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Space n) (r := r) B)

theorem coordinate_smooth_of_weak_connection (s : ∀ x,B x)
    (hs : C.LocallyLpSection volume 2 s) (k : C.Index)
    (Γ : Fin n → Space n → Matrix (Fin r) (Fin r) ℂ)
    (h : Fin n → Fin r → Space n → ℂ)
    (hΓ : ∀ j a b,ContDiffOn ℝ ∞ (fun x ↦ Γ j x a b) (C.chart k).target)
    (hh : ∀ j a,ContDiffOn ℝ ∞ (h j a) (C.chart k).target)
    (hw : ∀ j,LocalCovariantDbar.HasDerivativeOn (C.chart k).target (Γ j)
      (fun a x ↦ C.sectionCoordinate s k x a) (h j) j) :
    ∃ v : Fin r → Space n → ℂ,∀ a,ContDiffOn ℝ ∞ (v a) (C.chart k).target ∧
      v a=ᵐ[volume.restrict (C.chart k).target] (fun x ↦ C.sectionCoordinate s k x a) :=
  LocalCovariantDbar.smooth_representatives (C.chart k).open_target Γ
    (fun a x ↦ C.sectionCoordinate s k x a) h hΓ (hs k) hh hw

end ANNS.SmoothBundle.CoordinateCover
