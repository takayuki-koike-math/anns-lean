module

public import ANNS.ChapterI.LocalCovariantDbar
public import ANNS.ChapterI.MeasurableBundleInvariance

/-! # Local weak d-bar regularity in actual nontrivial bundle coordinates

The input section belongs to the established, cover-independent local L2
bundle class. In each genuine trivialization, continuous matrix connection
terms and weak covariant d-bar data give H1 representatives on smaller
domains. This is a local theorem; a global weak connection realization and
the general higher-order elliptic estimate are not assumed or asserted.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution Bundle
open scoped SchwartzMap

namespace ANNS.SmoothBundle.CoordinateCover
open WeakWirtinger

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Space n) (r := r) B)

theorem coordinate_h1_of_weak_connection (s : ∀ x,B x)
    (hs : C.LocallyLpSection volume 2 s) (k : C.Index)
    {U : Set (Space n)} (hU : MeasurableSet U) (hK : IsCompact (closure U))
    (hUT : closure U ⊆ (C.chart k).target)
    (Γ : Fin n → Space n → Matrix (Fin r) (Fin r) ℂ)
    (h : Fin n → Fin r → Space n → ℂ)
    (hΓ : ∀ j a b,ContinuousOn (fun x ↦ Γ j x a b) (C.chart k).target)
    (hh : ∀ j a,LocalLp.On (h j a) 2 volume (C.chart k).target)
    (hw : ∀ j,LocalCovariantDbar.HasDerivativeOn (C.chart k).target (Γ j)
      (fun a x ↦ C.sectionCoordinate s k x a) (h j) j) (a : Fin r) :
    ∃ u : Lp ℂ 2 (volume : Measure (Space n)),
      MemSobolev 1 2 (Lp.toTemperedDistributionCLM ℂ volume 2 u) ∧
        (u : Space n → ℂ)=ᵐ[volume.restrict U] (fun x ↦ C.sectionCoordinate s k x a) :=
  LocalCovariantDbar.exists_h1_on (C.chart k).open_target hU hK hUT Γ
    (fun a x ↦ C.sectionCoordinate s k x a) h hΓ (hs k) hh hw a

theorem coordinate_del_l2_of_weak_connection (s : ∀ x,B x)
    (hs : C.LocallyLpSection volume 2 s) (k : C.Index)
    {U : Set (Space n)} (hU : MeasurableSet U) (hK : IsCompact (closure U))
    (hUT : closure U ⊆ (C.chart k).target)
    (Γ : Fin n → Space n → Matrix (Fin r) (Fin r) ℂ)
    (h : Fin n → Fin r → Space n → ℂ)
    (hΓ : ∀ j a b,ContinuousOn (fun x ↦ Γ j x a b) (C.chart k).target)
    (hh : ∀ j a,LocalLp.On (h j a) 2 volume (C.chart k).target)
    (hw : ∀ j,LocalCovariantDbar.HasDerivativeOn (C.chart k).target (Γ j)
      (fun a x ↦ C.sectionCoordinate s k x a) (h j) j) (a : Fin r) (j : Fin n) :
    ∃ v : Space n → ℂ,MemLp v 2 (volume.restrict U) ∧
      LocalWeakWirtinger.HasDelOn U (fun x ↦ C.sectionCoordinate s k x a) v j := by
  obtain ⟨u,hu,he⟩ := C.coordinate_h1_of_weak_connection s hs k hU hK hUT Γ h hΓ hh hw a
  exact LocalWeakWirtinger.h1_del_on hU u hu he j

end ANNS.SmoothBundle.CoordinateCover
