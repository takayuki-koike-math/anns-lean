module

public import ANNS.ChapterI.GardingChartEnergy

/-! # Local Gårding estimate modulo a null error

For concentrating sequences the integrated energy differs by a null sequence from a nonnegative quantity controlling every order m jet.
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
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}

variable {K U : Set (Chart n)} {c : Chart n → ℂ} {F : Fin r → ℕ → Chart n → ℂ}

theorem NullJets.extend {k : ℕ} {f g : ℕ → Chart n → ℂ} {V : Set (Chart n)}
    (hf : NullJets U K k f) (ho : IsOpen V) (hk : K ⊆ V)
    (hg : ∀ t,ContDiff ℝ ∞ (g t)) (he : ∀ t,EqOn (f t) (g t) V) :
    NullJets univ K k g :=
  ⟨fun t ↦ (hg t).contDiffOn, fun w hw ↦ (hf.small w hw).congr
    (fun t ↦ (diff_congr ho (he t) w).mono hk)⟩

theorem garding_local {D : ℝ} (hU : IsOpen U) (hk : K ⊆ U) (hK : IsCompact K)
    (hA : ∀ z a b,ContDiffOn ℝ ∞ (fun y ↦ A z y a b) U)
    (hc : ContDiff ℝ ∞ c) (hcs : tsupport c ⊆ K) (hd : HasGardingBound A K D)
    (hl : ∀ a,NullJets U K (m-1) (F a))
    (hb : ∀ σ : ℕ → ℂ,Tendsto σ atTop (𝓝 0) → ∀ a,NullJets U K m (scaled σ (F a)))
    (v : ℕ → Fin r → Cut n) (hv : ∀ t a y,raw (v t) a y = c y * F a t y) :
    ∃ E : ℕ → ℝ,Tendsto (fun t ↦ (chartEnergy A c (fun a ↦ F a t)).re - E t) atTop (𝓝 0) ∧
      ∀ t,0 ≤ E t ∧ ∀ (α : MultiIndex n m) (a : Fin r), ‖jet α (v t a)‖^2 ≤ D * E t := by
  obtain ⟨V,ho,hv',_,T,he,ht⟩ := smooth_window_extension hU hk hK
  let B : Coefficients n r (2*m) := fun z y a b ↦ T (fun u ↦ A z u a b) y
  let G := fun a t ↦ T (F a t)
  have hB := fun z a b ↦ ht _ (hA z a b)
  have hE (z) : EqOn (A z) (B z) V :=
    fun _ hy ↦ funext fun a ↦ funext fun b ↦ he (fun y ↦ A z y a b) hy
  have hG (a t) : ContDiff ℝ ∞ (G a t) := ht _ ((hl a).smooth t)
  have hL (a) : LowerFamily K m (G a) := by
    refine ⟨(hl a).extend ho hv' (hG a) (fun t ↦ he _),fun σ hσ ↦ ?_⟩
    exact (hb σ hσ a).extend ho hv' (fun t ↦ contDiff_const.mul (hG a t))
      (fun t _ hy ↦ congrArg (σ t * ·) (he (F a t) hy))
  have hs (t a) : tsupport (raw (v t) a) ⊆ K := by
    rw [funext (hv t a)]
    exact tsupport_mul_subset_left.trans hcs
  have hvg (t) : raw (v t) = (fun a y ↦ c y * G a t y) := by
    funext a y
    rw [hv]
    by_cases hy : y ∈ V
    · exact congrArg (c y * ·) (he (F a t) hy)
    · simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport c from fun h ↦ hy (hv' (hcs h)))]
  refine ⟨fun t ↦ (balancedEnergy B (raw (v t))).re,?_,
    fun t ↦ hd B hB (fun z ↦ (hE z).mono hv') (v t) (hs t)⟩
  have h := weighted_limit (A := B) hK hL hB hc hcs
  have hr := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.zero_re] at hr
  refine hr.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only [comp_def]
  rw [chartEnergy_congr (hcs.trans hv') ho hE (fun a ↦ he (F a t)),chartEnergy_eq
    (A := B) hB hc (hK.of_isClosed_subset (isClosed_tsupport _) hcs) (fun a ↦ hG a t),
    hvg,Complex.sub_re]

end ANNS.EllipticLocal
