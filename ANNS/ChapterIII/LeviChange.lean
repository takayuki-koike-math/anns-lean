module

public import ANNS.ChapterIII.ComplexHyperplane
public import ANNS.ChapterIII.VanishingProduct

/-! # ANNS III.1.12(ii)–(iii). Independence of complex tangents and scaling of the Levi form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {n : ℕ} {ρ σ a : H n → ℝ} {M : Set (H n)} {x : H n}

theorem del_scale (hρ : DifferentiableAt ℝ ρ x) (hσ : DifferentiableAt ℝ σ x)
    {c : ℝ} (he : fderiv ℝ σ x = c • fderiv ℝ ρ x) :
    del σ x = (c:ℂ) • del ρ x := by
  apply LinearMap.ext
  intro u
  rw [LinearMap.smul_apply, partial_eq hσ, partial_eq hρ, he]
  simp only [smul_apply, smul_eq_mul, ofReal_mul]
  ring

theorem tangent_scale {c : ℝ} (hc : c ≠ 0) (he : del σ x = (c:ℂ) • del ρ x) :
    tangent σ x = tangent ρ x := by
  ext u
  rw [tangent,tangent,LinearMap.mem_ker,LinearMap.mem_ker,he,LinearMap.smul_apply,
    smul_eq_zero,or_iff_right (by exact_mod_cast hc : (c:ℂ) ≠ 0)]

theorem mini_exercise_1_12_ii (hρ : DifferentiableAt ℝ ρ x) (hσ : DifferentiableAt ℝ σ x)
    (hz : ρ x = 0) (ha : DifferentiableAt ℝ a x) (hu : a x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, σ y = a y * ρ y) :
    fderiv ℝ σ x = a x • fderiv ℝ ρ x ∧ del σ x = (a x : ℂ) • del ρ x ∧
    tangent σ x = tangent ρ x := by
  have h₁ := first_change hρ ha he hz
  have h₂ := del_scale hρ hσ h₁
  exact ⟨h₁,h₂,tangent_scale hu h₂⟩

theorem formula_393_real (hρ : ContDiffAt ℝ 2 ρ x) (hz : ρ x = 0)
    (ha : ContDiffAt ℝ 1 a x) (he : ∀ᶠ y in 𝓝 x, σ y = a y * ρ y) (u v : H n) :
    form σ x u v = (a x:ℂ) * form ρ x u v +
      del a x u * Db (lift ρ) x v + del ρ x u * Db (lift a) x v := by
  have hm : lift σ =ᶠ[𝓝 x] fun z ↦ lift a z * lift ρ z := by
    filter_upwards [he] with y hy
    simp only [lift,hy,ofReal_mul]
  exact (levi_congr hm u v).trans
    (formula_393 (smooth_lift hρ) (by simp [lift,hz]) (smooth_lift ha) u v)

theorem mini_exercise_1_12_iii (hρ : ContDiffAt ℝ 2 ρ x) (hz : ρ x = 0)
    (ha : ContDiffAt ℝ 1 a x) (he : ∀ᶠ y in 𝓝 x, σ y = a y * ρ y)
    {u v : H n} (hu : u ∈ tangent ρ x) (hv : v ∈ tangent ρ x) :
    form σ x u v = (a x:ℂ) * form ρ x u v := by
  rw [formula_393_real hρ hz ha he, db_zero (hρ.differentiableAt (by norm_num)) hv,
    show del ρ x u = 0 from hu]
  ring

/-- One open set works simultaneously for all points of M in that set. -/
theorem compare_near (hr : Defines M 2 ρ x) (hs : Defines M 2 σ x) {U : Set (H n)}
    (hU : U ∈ 𝓝 x) :
    ∃ (V : Set (H n)) (a : H n → ℝ), x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ 1 a V ∧
      (∀ y ∈ V, a y ≠ 0 ∧ σ y = a y * ρ y) ∧
      ((∀ᶠ z in 𝓝 x, ρ z < 0 ↔ σ z < 0) → ∀ y ∈ V, 0 < a y) ∧
      ∀ y ∈ V ∩ M, fderiv ℝ σ y = a y • fderiv ℝ ρ y ∧
        del σ y = (a y : ℂ) • del ρ y ∧ tangent σ y = tangent ρ y ∧
        ∀ u ∈ tangent ρ y, ∀ v ∈ tangent ρ y, form σ y u v = (a y:ℂ) * form ρ y u v := by
  obtain ⟨V,a,hx,ho,hv,ha,he,hp⟩ := comparison (k := 1) hr hs (by simp)
    (inter_mem hU ((hr.near (by norm_num)).and (hs.near (by norm_num))))
  refine ⟨V,a,hx,ho,fun _ h ↦ (hv h).1,ha,he,hp,?_⟩
  rintro y ⟨hy,hm⟩
  have h₁ := (hv hy).2.1 hm
  have h₂ := (hv hy).2.2 hm
  have hρ : ContDiffAt ℝ 2 ρ y := Filter.Eventually.self_of_nhds h₁.regularity
  have hσ : ContDiffAt ℝ 2 σ y := Filter.Eventually.self_of_nhds h₂.regularity
  have hay := ha.contDiffAt (ho.mem_nhds hy)
  have hy' : ∀ᶠ z in 𝓝 y, σ z = a z * ρ z := by
    filter_upwards [ho.mem_nhds hy] with z hz using (he z hz).2
  obtain ⟨h₃,h₄,h₅⟩ := mini_exercise_1_12_ii (hρ.differentiableAt (by norm_num))
    (hσ.differentiableAt (by norm_num)) h₁.zero (hay.differentiableAt (by simp)) (he y hy).1 hy'
  exact ⟨h₃,h₄,h₅,fun _ hu _ hw ↦ mini_exercise_1_12_iii hρ h₁.zero hay hy' hu hw⟩

end ANNS.ChapterIII.Hypersurface
