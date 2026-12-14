module

public import ANNS.ChapterI.EllipticForcedCutoff

/-! # Interior smoothness for inhomogeneous weak elliptic systems with L² data

Neither the solution nor its derivatives have boundary conditions. Only ellipticity at the point and positive order are needed.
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

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

variable {U K : Set (Chart n)}
    {H : Fin r → FullIndex n r m → ℕ → Chart n → ℂ}
    {ψ F G : Fin r → ℕ → Chart n → ℂ}
    {σ : ℕ → ℂ}


def SmoothNearL2 (u : Fin r → L2Chart n) (x : Chart n) : Prop :=
  ∃ W : Set (Chart n),IsOpen W ∧ x ∈ W ∧ ∃ h : Fin r → Chart n → ℂ,
    (∀ a,ContDiff ℝ ∞ (h a)) ∧ ∀ a,∀ᵐ y ∂volume,y ∈ W → u a y = h a y

theorem smooth_L2_global_coefficients (hU : IsOpen U) (hx : x ∈ U)
    (hm : 0 < m) (h : EllipticAt A x)
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    {u : Fin r → L2Chart n} {g : Fin r → Chart n → ℂ}
    (hg : ∀ a,ContDiff ℝ ∞ (g a))
    (he : SolvesByDuality U A (fun a ↦ testPair (u a)) g) :
    SmoothNearL2 u x := by
  choose f ht hr using fun a ↦ dense_rapid_approximation (compactL2_dense volume)
    (continuous_id' (X := L2Chart n)) (u a)
  let v := fun a t ↦ compactL2 volume (f a t)
  let R := fun a t ↦ (f a t).val.val
  have hv : ∀ a t,v a t =ᵐ[volume] R a t := fun a t ↦ compactL2_ae volume _
  have hR : ∀ a t,ContDiff ℝ ∞ (R a t) := fun a t ↦ smooth _ _ (f a t).val
  obtain ⟨Z,hZ,hxZ,hz⟩ := dual_neighborhood hm h
    (fun a z ↦ (hA ⟨Fin.last m,z.1⟩ a z.2).continuous)
  let V := Z ∩ U
  have hV : IsOpen V := hZ.inter hU
  have he' : SolvesByDuality V A (fun a ↦ testPair (u a)) g :=
    fun K hk ↦ he K (hk.trans inter_subset_right)
  have hw := rapid_L2_residual hV hA he' hv hR hr
  obtain ⟨c,hc,hcs,hcv,hone⟩ := cutoff_window hV
    (singleton_subset_iff.mpr (show x ∈ V from ⟨hxZ,hx⟩)) isCompact_singleton
  have hd (a) : ControlledDifferences (fun t y ↦ c y * R a t y) := by
    intro σ hσ w
    have hq := forced_all_differences hV hA (fun K hk ↦ hz K (hk.trans inter_subset_left))
      (fun b t ↦ contDiff_const.mul (hR b t)) (fun b ↦ scaled_L2_null (hv b) (ht b) hσ)
      (hw.difference_bound hV hA hR hg hσ)
    have hv' := localized_quotients hV hc hcv hcs (fun z ↦ hq z a) w
    convert hv' using 2
    funext t y
    exact mul_left_comm _ _ _
  choose b hb ha using fun a ↦ smooth_cutoff_limit (hv a) (ht a) (hR a) hc hcs (hd a)
  refine ⟨_,isOpen_interior,hone (mem_singleton x),b,hb,?_⟩
  intro a
  filter_upwards [ha a] with y hy hy'
  rw [hy,show c y = 1 from interior_subset hy',one_mul]

end ANNS.EllipticLocal
