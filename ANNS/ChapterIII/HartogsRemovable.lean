module

public import ANNS.ChapterIII.HartogsPolarShell

/-! # ANNS III.2.147. Two consequences of the Kugelsatz -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open Complex Set Filter Metric Oka.Cauchy
open scoped Topology Classical
namespace ANNS.ChapterIII.Hartogs.Figure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set (E × ℂ)} {f : E × ℂ → ℂ} {D : Set E} {p : E × ℂ} {z : E} {w : ℂ}
    {r s R ρ σ : ℝ}

open ComplexTangent FubiniStudy ComplexGeometry
variable {n : ℕ}

variable {c : H n} {g : H n → ℂ}

theorem spherical_shell (hn : 2 ≤ n) (hr : 0 ≤ r) (hR : r < R)
    (hf : AnalyticOnNhd ℂ g (euclideanBall c R \ closedInner c r)) :
    ExtendsUniquely g (euclideanBall c R \ closedInner c r) (euclideanBall c R) := by
  refine kugelsatz hn (hr.trans_lt hR) ?_ ?_ (shell_connected c (by omega) hr hR) hf
  · rw [closed_inner_image c hr]
    exact (isCompact_closedBall (0 : Eucl n) r).image (centered_cont c)
  exact fun z hz => lt_of_le_of_lt hz ((sq_lt_sq₀ hr (hr.trans hR.le)).mpr hR)

theorem isolated (hn : 2 ≤ n) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ g (euclideanBall c R \ {c})) :
    ExtendsUniquely g (euclideanBall c R \ {c}) (euclideanBall c R) := by
  have e : closedInner c 0 = {c} := by
    rw [closed_inner_image c le_rfl,closedBall_zero,image_singleton]
    simp [centered]
  rw [← e] at hf ⊢
  exact spherical_shell hn le_rfl hR hf

/-- Only the punctured germ of the function at the point is needed. -/
theorem removable (hn : 2 ≤ n)
    (hf : ∀ᶠ x in 𝓝[≠] c,AnalyticAt ℂ g x) :
    ∃ G,AnalyticAt ℂ G c ∧ G =ᶠ[𝓝[≠] c] g := by
  rw [eventually_nhdsWithin_iff] at hf
  have hb : Tendsto (centered c) (𝓝 (0 : Eucl n)) (𝓝 c) := by
    simpa only [show centered c (0:Eucl n) = c by simp [centered]] using
      (centered_cont c).tendsto (0 : Eucl n)
  have hp : ∀ᶠ y in 𝓝 (0 : Eucl n),centered c y ∈ ({c}:Set (H n))ᶜ →
      AnalyticAt ℂ g (centered c y) := hb.eventually hf
  obtain ⟨δ,hδ,ht⟩ := Metric.eventually_nhds_iff.mp hp
  have ha : AnalyticOnNhd ℂ g (euclideanBall c δ \ {c}) := by
    intro z hz
    obtain ⟨x,rfl⟩ := centered_surj c z
    have h : FubiniStudy.sq (centered c x - c) < δ^2 := hz.1
    rw [centered_sq,sq_lt_sq₀ (norm_nonneg _) hδ.le] at h
    exact @ht x (by simpa using h) hz.2
  obtain ⟨G,hG,he,_⟩ := isolated hn hδ ha
  have hc : c ∈ euclideanBall c δ := by
    change FubiniStudy.sq (c-c) < δ^2
    simpa [FubiniStudy.sq] using pow_pos hδ 2
  have ho : IsOpen (euclideanBall c δ) :=
    isOpen_lt (smooth_sq.continuous.comp (continuous_id.sub continuous_const)) continuous_const
  refine ⟨G,hG _ hc,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hc),self_mem_nhdsWithin]
    with x hx hx'
  exact he ⟨hx,hx'⟩

end ANNS.ChapterIII.Hartogs.Figure