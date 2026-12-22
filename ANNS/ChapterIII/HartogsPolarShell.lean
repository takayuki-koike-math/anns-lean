module

public import ANNS.ChapterIII.HartogsTranslatedBall

/-! # ANNS III.2.147. The shell and the punctured ball -/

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

/-- Polar coordinates, including a shell with inner radius zero. -/
theorem polar_shell {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hd : 1 < Module.rank ℝ V) (hr : 0 ≤ r) :
    IsPreconnected {x : V | r < ‖x‖ ∧ ‖x‖ < R} := by
  let g : V × ℝ → V := fun p => p.2 • p.1
  have he : {x : V | r < ‖x‖ ∧ ‖x‖ < R} = g '' (sphere (0:V) 1 ×ˢ Ioo r R) := by
    ext x
    constructor
    · rintro ⟨h,h'⟩
      have ht := hr.trans_lt h
      refine ⟨(‖x‖⁻¹ • x,‖x‖),⟨?_,h,h'⟩,smul_inv_smul₀ ht.ne' x⟩
      change ‖x‖⁻¹ • x ∈ sphere (0:V) 1
      simp [norm_smul,ht.ne']
    rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
    have h : ‖u‖ = 1 := by simpa using hu
    have h' : ‖g (u,t)‖ = t := by
      simp [g,norm_smul,h,Real.norm_eq_abs,abs_of_pos (hr.trans_lt ht.1)]
    exact show r < ‖g (u,t)‖ ∧ ‖g (u,t)‖ < R by rw [h']; exact ht
  rw [he]
  exact ((isPreconnected_sphere hd (0:V) 1).prod isPreconnected_Ioo).image g
    (continuous_snd.smul continuous_fst).continuousOn

abbrev Eucl (n : ℕ) := EuclideanSpace ℂ (Fin n)
def ambient (n : ℕ) : Eucl n ≃L[ℂ] H n := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)
def centered (c : H n) (u : Eucl n) := ambient n u + c

theorem centered_cont (c : H n) : Continuous (centered c) :=
  (ambient n).continuous.add continuous_const

theorem centered_surj (c : H n) : Function.Surjective (centered c) := by
  intro x
  exact ⟨(ambient n).symm (x-c),by simp [centered]⟩

theorem centered_sq (c : H n) (x : Eucl n) :
    FubiniStudy.sq (centered c x - c) = ‖x‖^2 := by
  rw [centered,add_sub_cancel_right,EuclideanSpace.norm_sq_eq]
  rfl

def closedInner (c : H n) (r : ℝ) := {z | FubiniStudy.sq (z-c) ≤ r^2}

theorem closed_inner_image (c : H n) (hr : 0 ≤ r) :
    closedInner c r = centered c '' closedBall 0 r := by
  ext z
  obtain ⟨x,rfl⟩ := centered_surj c z
  constructor
  · intro h
    change FubiniStudy.sq (centered c x - c) ≤ r^2 at h
    rw [centered_sq,sq_le_sq₀ (norm_nonneg _) hr] at h
    exact ⟨_,by simpa using h,rfl⟩
  rintro ⟨y,hy,he⟩
  rw [← he]
  change FubiniStudy.sq (centered c y - c) ≤ r^2
  rw [centered_sq,sq_le_sq₀ (norm_nonneg _) hr]
  simpa using hy

theorem shell_image (c : H n) (hr : 0 ≤ r) (hR : r < R) :
    euclideanBall c R \ closedInner c r =
      centered c '' {x : Eucl n | r < ‖x‖ ∧ ‖x‖ < R} := by
  have ha (u : Eucl n) :
      centered c u ∈ euclideanBall c R \ closedInner c r ↔ r < ‖u‖ ∧ ‖u‖ < R := by
    change FubiniStudy.sq (centered c u - c) < R^2 ∧ ¬ FubiniStudy.sq (centered c u - c) ≤ r^2 ↔ _
    rw [centered_sq,not_le,sq_lt_sq₀ (norm_nonneg _) (hr.trans hR.le),
      sq_lt_sq₀ hr (norm_nonneg _),and_comm]
  ext z
  constructor
  · obtain ⟨x,rfl⟩ := centered_surj c z
    exact fun h => ⟨x,(ha x).mp h,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact (ha x).mpr hx

theorem shell_connected (c : H n) (hn : 0 < n) (hr : 0 ≤ r) (hR : r < R) :
    IsPreconnected (euclideanBall c R \ closedInner c r) := by
  have hd : 1 < Module.rank ℝ (Eucl n) := by
    rw [← Module.finrank_eq_rank,← Module.finrank_mul_finrank ℝ ℂ,
      Complex.finrank_real_complex,show Module.finrank ℂ (Eucl n) = n by simp [Eucl]]
    exact_mod_cast show 1 < 2*n by omega
  rw [shell_image c hr hR]
  exact (polar_shell hd hr).image _ (centered_cont c).continuousOn

end ANNS.ChapterIII.Hartogs.Figure