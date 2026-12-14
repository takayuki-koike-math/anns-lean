module

public import ANNS.ChapterI.EllipticDifferenceExtension

/-! # Local regularity estimates on an arbitrary interior compact set

Only the equation and the top estimate inside the window are used. No global elliptic extension is required.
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

theorem local_system_differences (hU : IsOpen U) (hm : 0 < m)
    (hA : ∀ z a b,ContDiffOn ℝ ∞ (fun x ↦ A z x a b) U) (hw : WindowEstimate A U)
    (hF : ∀ b t, ContDiffOn ℝ ∞ (F b t) U) (hf : ∀ b,LocalJets U m (F b))
    {σ : ℕ → ℂ} (hσ : Tendsto σ atTop (𝓝 0))
    {g : Fin r → Chart n → ℂ} (hg : ∀ a,ContDiffOn ℝ ∞ (g a) U)
    (ho : ∀ a,RapidNull U (fun t x ↦ operatorFamily A F a t x - σ t * g a x))
    {c : Chart n → ℂ} (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c)
    (hs : tsupport c ⊆ U) (w : List (Fin n)) (b : Fin r) :
    Vanishes univ (quotients w (fun t x ↦ c x * F b t x)) := by
  obtain ⟨V,hV,hk,hv,T,he,ht⟩ := smooth_window_extension hU hs hcs
  let A' : Coefficients n r m := fun z x ↦ Matrix.of fun a d ↦ T (fun y ↦ A z y a d) x
  let G := fun a t ↦ T (F a t)
  have hA' : ∀ z a d,ContDiff ℝ ∞ (fun x ↦ A' z x a d) :=
    fun z a d ↦ ht _ (hA z a d)
  have heq : ∀ z a d,EqOn (fun x ↦ A z x a d) (fun x ↦ A' z x a d) V :=
    fun z a d ↦ he _
  have hs' : ∀ a t,ContDiff ℝ ∞ (G a t) := fun a t ↦ ht _ (hF a t)
  have hr (a : Fin r) : RapidNull V (fun t x ↦ operatorFamily A' G a t x - σ t * T (g a) x) := by
    intro p K hl hK
    refine (ho a p K (hl.trans hv) hK).congr ?_
    intro t x hx
    dsimp only
    rw [operatorFamily_congr (F := F) (G := G) hV heq (fun _ _ ↦ he _) a t (hl hx),he (g a) (hl hx)]
  have hG (a : Fin r) : LocalJets V m (G a) := by
    intro K hl hK
    have h := hf a K (hl.trans hv) hK
    exact (NullJets.mk (U := V) (fun t ↦ (h.smooth t).mono hv) h.small).congr hV hl fun t ↦ he _
  have hq := all_quotient_jets hV hm hA' (hw.congr hv heq) hs' hG
    (fun z a ↦ quotients_rapid_add hV hσ (ht _ (hg a)) (hr a) z)
  have hcut : (fun t x ↦ c x * F b t x) = (fun t x ↦ c x * G b t x) := by
    funext t x
    by_cases hx : x ∈ tsupport c
    · exact congrArg (c x * ·) (he (F b t) (hk hx))
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]
  rw [hcut]
  exact localized_quotients hV hc hk hcs
    (fun z K hl hK ↦ (hq z b K hl hK).value) w

end ANNS.EllipticLocal
