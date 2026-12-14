module

public import ANNS.ChapterI.LocalConvolutionTests
public import ANNS.ChapterI.LocallyLpOperations
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Locally smooth coefficients times compact tests

Only smoothness on the open domain is used: the coefficient need not have
temperate growth or a smooth extension outside that domain. The test
product is constructed as an actual Schwartz function.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory LineDeriv Topology
open scoped SchwartzMap ContDiff

namespace ANNS.LocalWeakWirtinger
open WeakWirtinger

theorem supported_product_smooth {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a Ω) (φ : 𝓢(Space n,ℂ))
    (hs : tsupport (φ : Space n → ℂ) ⊆ Ω) :
    ContDiff ℝ ∞ (fun x ↦ a x*φ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact (ha.contDiffAt (hΩ.mem_nhds hx)).mul (φ.contDiffAt ⊤)
  · have hz : (φ : Space n → ℂ)=ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hs h))
    have hzero : ContDiffAt ℝ ∞ (fun _ : Space n ↦ (0 : ℂ)) x := contDiffAt_const
    apply hzero.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy,mul_zero]

def productTest {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a Ω) (φ : 𝓢(Space n,ℂ))
    (hc : HasCompactSupport (φ : Space n → ℂ))
    (hs : tsupport (φ : Space n → ℂ) ⊆ Ω) : 𝓢(Space n,ℂ) :=
  (hc.mul_left (f := a)).toSchwartzMap (supported_product_smooth hΩ ha φ hs)

theorem productTest_apply {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a Ω) (φ : 𝓢(Space n,ℂ))
    (hc : HasCompactSupport (φ : Space n → ℂ))
    (hs : tsupport (φ : Space n → ℂ) ⊆ Ω) (x : Space n) :
    productTest hΩ ha φ hc hs x=a x*φ x := rfl

theorem productTest_tsupport {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a Ω) (φ : 𝓢(Space n,ℂ))
    (hc : HasCompactSupport (φ : Space n → ℂ))
    (hs : tsupport (φ : Space n → ℂ) ⊆ Ω) :
    tsupport (productTest hΩ ha φ hc hs : Space n → ℂ) ⊆ tsupport (φ : Space n → ℂ) :=
  tsupport_mul_subset_right

theorem productTest_compact {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a Ω) (φ : 𝓢(Space n,ℂ))
    (hc : HasCompactSupport (φ : Space n → ℂ))
    (hs : tsupport (φ : Space n → ℂ) ⊆ Ω) :
    HasCompactSupport (productTest hΩ ha φ hc hs : Space n → ℂ) := hc.mul_left

theorem dbar_contDiffOn {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a Ω) (j : Fin n) :
    ContDiffOn ℝ ∞ (LocalConvolution.dbar j a) Ω := by
  have hd := ha.fderiv_of_isOpen (m := ∞) hΩ (by simp)
  exact contDiffOn_const.mul ((hd.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (hd.clm_apply contDiffOn_const)))

theorem productTest_dbar {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a Ω) (φ : 𝓢(Space n,ℂ))
    (hc : HasCompactSupport (φ : Space n → ℂ))
    (hs : tsupport (φ : Space n → ℂ) ⊆ Ω) (j : Fin n) (x : Space n) :
    WirtingerEnergy.dbar j (productTest hΩ ha φ hc hs) x=
      LocalConvolution.dbar j a x*φ x+a x*WirtingerEnergy.dbar j φ x := by
  by_cases hx : x ∈ Ω
  · have hd := (ha.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    simp only [WirtingerEnergy.dbar,smul_apply,add_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv,smul_eq_mul,LocalConvolution.dbar]
    change (1/2 : ℂ)*((fderiv ℝ (a*(φ : Space n → ℂ)) x) (realDirection j)+
      Complex.I*(fderiv ℝ (a*(φ : Space n → ℂ)) x) (imagDirection j))=_
    rw [fderiv_mul hd φ.differentiableAt]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  · have hz : x ∉ tsupport (φ : Space n → ℂ) := fun h ↦ hx (hs h)
    rw [dbar_zero_off_support j _ (fun h ↦ hz (productTest_tsupport hΩ ha φ hc hs h)),
      image_eq_zero_of_notMem_tsupport hz,dbar_zero_off_support j φ hz]
    simp

theorem coefficient_test_integrable {n : ℕ} {Ω : Set (Space n)}
    {f a : Space n → ℂ} (hf : LocalLp.On f 2 volume Ω) (ha : ContinuousOn a Ω)
    (φ : 𝓢(Space n,ℂ)) (hc : HasCompactSupport (φ : Space n → ℂ))
    (hs : tsupport (φ : Space n → ℂ) ⊆ Ω) :
    Integrable (fun x ↦ φ x*a x*f x) := by
  let : IsFiniteMeasure ((volume : Measure (Space n)).restrict (tsupport (φ : Space n → ℂ))) :=
    ⟨by simpa using hc.measure_lt_top (μ := volume)⟩
  have hi := (hf.memLp_compact hs hc).integrable (by norm_num)
  have hh : IntegrableOn (fun x ↦ φ x*a x*f x) (tsupport (φ : Space n → ℂ)) :=
    IntegrableOn.continuousOn_mul (φ.continuous.continuousOn.mul (ha.mono hs)) hi hc
  apply (integrableOn_iff_integrable_of_support_subset _).mp hh
  intro x hx
  by_contra hn
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])

end ANNS.LocalWeakWirtinger
