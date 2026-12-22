module

public import ANNS.ChapterIII.MontelSequence
public import ANNS.ChapterIII.ComplexLineAtlas

/-! # ANNS III.2.176. Montel compactness for a plane domain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas

theorem montel (ho : IsOpen U) {F : ℕ → ℂ → ℂ}
    (hf : ∀ i,AnalyticOnNhd ℂ (F i) U)
    (hb : ∀ S, S ⊆ U → IsCompact S → ∃ C : ℝ, ∀ i,∀ z ∈ S,‖F i z‖ ≤ C) :
    ∃ (g : ℂ → ℂ) (φ : ℕ → ℕ),StrictMono φ ∧ AnalyticOnNhd ℂ g U ∧
      TendstoLocallyUniformlyOn (F ∘ φ) g atTop U := by
  let V : Set (H 1) := lineHomeo.symm ⁻¹' U
  have hV : IsOpen V := ho.preimage lineHomeo.symm.continuous
  have he (x : H 1) : AnalyticAt ℂ lineHomeo.symm x :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _
  have hd (i : ℕ) : DifferentiableOn ℂ (F i ∘ lineHomeo.symm) V :=
    fun x hx => ((hf i _ hx).comp (he x)).differentiableAt.differentiableWithinAt
  have hk (S : Set (H 1)) (hs : S ⊆ V) (hS : IsCompact S) :
      ∃ C : ℝ,∀ i,∀ x ∈ S,‖(F i ∘ lineHomeo.symm) x‖ ≤ C := by
    obtain ⟨C,hC⟩ := hb (lineHomeo.symm '' S) (image_subset_iff.mpr hs)
      (hS.image lineHomeo.symm.continuous)
    exact ⟨C,fun i x hx => hC i _ ⟨x,hx,rfl⟩⟩
  obtain ⟨g,φ,hφ,hg,hlim,_⟩ := Holomorphic.montel_sequence hV hd hk
  have hs : MapsTo lineHomeo U V := fun _ hx => hx
  refine ⟨g ∘ lineHomeo,φ,hφ,fun z hz => (hg _ (hs hz)).comp
    (show AnalyticAt ℂ lineHomeo z from
      (analyticAt_pi_iff (f:=fun _ : Fin 1 => (id : ℂ → ℂ))).mpr fun _ => analyticAt_id),?_⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr
  intro S hS hc
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp hlim
    (lineHomeo '' S) ((hs.mono_left hS).image_subset) (hc.image lineHomeo.continuous)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with i hi x hx
  exact hi _ ⟨x,hx,rfl⟩

end ANNS.ChapterIII.Uniformization
