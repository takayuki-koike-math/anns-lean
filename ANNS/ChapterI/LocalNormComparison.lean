module

public import ANNS.Foundations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact

/-! # Locally uniform comparison of varying finite-dimensional norms

Compactness of the model unit sphere supplies a uniform comparison at one
base point. The tube lemma makes it uniform on a base neighborhood; homogeneity
then extends the bound to every vector. No comparison constant is an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Metric

namespace ANNS.LocalNormComparison

variable {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]

theorem locally_uniform_bound (N P : X → F → ℝ)
    (hN : Continuous (fun z : X × F ↦ N z.1 z.2))
    (hP : Continuous (fun z : X × F ↦ P z.1 z.2))
    (hN0 : ∀ x,N x 0=0) (hP0 : ∀ x,P x 0=0)
    (hNs : ∀ x a v,N x (a • v)=|a| * N x v)
    (hPs : ∀ x a v,P x (a • v)=|a| * P x v)
    (hPpos : ∀ x v,v ≠ 0 → 0 < P x v) (x₀ : X) :
    ∃ U : Set X,IsOpen U ∧ x₀ ∈ U ∧ ∃ c : ℝ,0 < c ∧
      ∀ x ∈ U,∀ v,N x v ≤ c * P x v := by
  let S : Set F := sphere 0 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hne {v : F} (hv : v ∈ S) : v ≠ 0 := by
    intro hz
    simp [S,hz] at hv
  have hNbase : Continuous (N x₀) := hN.comp (continuous_const.prodMk continuous_id)
  have hPbase : Continuous (P x₀) := hP.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,ha⟩ := hS.exists_bound_of_continuousOn
    (hNbase.continuousOn.div hPbase.continuousOn (fun v hv ↦ (hPpos x₀ v (hne hv)).ne'))
  let c : ℝ := max a 0 + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hac : a < c := lt_add_of_le_of_pos (le_max_left a 0) zero_lt_one
  have hbase (v : F) (hv : v ∈ S) : N x₀ v < c * P x₀ v := by
    have hratio : N x₀ v / P x₀ v ≤ a := (le_abs_self _).trans (ha v hv)
    have hle := (div_le_iff₀ (hPpos x₀ v (hne hv))).mp hratio
    exact hle.trans_lt (mul_lt_mul_of_pos_right hac (hPpos x₀ v (hne hv)))
  let O : Set (X × F) := {z | N z.1 z.2 < c * P z.1 z.2}
  have hO : IsOpen O := isOpen_lt hN (hP.const_mul c)
  have hprod : ({x₀} : Set X) ×ˢ S ⊆ O := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    rcases mem_singleton_iff.mp hx with rfl
    exact hbase v hv
  obtain ⟨U,V,hU,_hV,hxU,hSV,hUV⟩ := generalized_tube_lemma isCompact_singleton hS hO hprod
  refine ⟨U,hU,hxU (mem_singleton x₀),c,hc,?_⟩
  intro x hx v
  by_cases hv : v=0
  · simp only [hv,hN0,hP0,mul_zero,le_refl]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw : ‖v‖⁻¹ • v ∈ S := by
      simp only [S,mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    have hb' := hUV (show (x,‖v‖⁻¹ • v) ∈ U ×ˢ V from ⟨hx,hSV hw⟩)
    change N x (‖v‖⁻¹ • v) < c * P x (‖v‖⁻¹ • v) at hb'
    have hb := hb'.le
    rw [hNs,hPs,abs_of_pos (inv_pos.mpr hn)] at hb
    apply le_of_mul_le_mul_left (a := ‖v‖⁻¹) _ (inv_pos.mpr hn)
    simpa only [mul_left_comm] using hb

end ANNS.LocalNormComparison
