module

public import ANNS.ChapterI.EllipticDifferenceSupports
public import ANNS.ChapterI.EllipticDifferenceResidual
public import ANNS.ChapterI.CompactZeroExtension

/-! # Extension strictly inside one coordinate domain

A single cutoff extends the coefficients, all input functions and the prescribed right hand side. Values outside the new window play no role in the equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

variable {n r m : ℕ} {U : Set (Chart n)} {A : Coefficients n r m}
    {F : Fin r → ℕ → Chart n → ℂ}


theorem smooth_window_extension {K : Set (Chart n)} (ho : IsOpen U)
    (hk : K ⊆ U) (hK : IsCompact K) :
    ∃ V : Set (Chart n), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∃ T : (Chart n → ℂ) → Chart n → ℂ,
        (∀ f,EqOn f (T f) V) ∧ (∀ f,ContDiffOn ℝ ∞ f U → ContDiff ℝ ∞ (T f)) := by
  obtain ⟨ψ,hψ,_,hcu,hce⟩ := cutoff_window ho hk hK
  refine ⟨U ∩ interior {x | ψ x = 1},ho.inter isOpen_interior,subset_inter hk hce,
    inter_subset_left,fun f ↦ U.indicator (fun x ↦ ψ x * f x),?_,?_⟩
  · intro f x hx
    dsimp only
    rw [indicator_of_mem hx.1,show ψ x = 1 from interior_subset hx.2,one_mul]
  · intro f hf
    exact LocalCalculus.contDiff_indicator ho (isClosed_tsupport _) hcu (hψ.contDiffOn.mul hf)
      fun _ _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]

theorem WindowEstimate.congr {V : Set (Chart n)} {A' : Coefficients n r m}
    (hw : WindowEstimate A U) (hs : V ⊆ U)
    (he : ∀ z a b, EqOn (fun x ↦ A z x a b) (fun x ↦ A' z x a b) V) :
    WindowEstimate A' V := by
  intro K hk hK
  obtain ⟨D,h⟩ := hw K (hk.trans hs) hK
  refine ⟨D,fun f g hf hg ↦ h f g hf ?_⟩
  intro a
  filter_upwards [hg a] with x hx hxK
  have hh (z : TopIndex n r m) : entry A x a z = entry A' x a z := by
    exact he ⟨Fin.last m,z.1⟩ a z.2 (hk hxK)
  simpa only [principal,hh] using hx hxK

theorem operatorFamily_congr {A' : Coefficients n r m} {G : Fin r → ℕ → Chart n → ℂ}
    (ho : IsOpen U) (he : ∀ z a b,EqOn (fun x ↦ A z x a b) (fun x ↦ A' z x a b) U)
    (hf : ∀ b t,EqOn (F b t) (G b t) U) (a : Fin r) (t : ℕ) :
    EqOn (operatorFamily A F a t) (operatorFamily A' G a t) U := by
  intro x hx
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg₂ (· * ·) (he z a b hx) (diff_congr ho (hf b t) (canonicalWord z.2) hx)

end ANNS.EllipticLocal
