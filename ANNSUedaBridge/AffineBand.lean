module

public import ANNSUedaBridge.AffineContact

/-! # ANNS V.4.10. Two boundary maximum principle on every compact annular band. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}


open Plurisubharmonic
variable {D : Bundle A B J} {x : X} {y : Y} {u : Y → WithBot ℝ}
namespace Gauge
variable (p : Gauge D)

/-- Choose, among all contacts on the compact band, one with largest Ψ.
The radial probe rules out an interior value. The slope b is arbitrary. -/
theorem band [PreconnectedSpace X] [T2Space X] [CompactSpace X]
    (hn : ¬ D.HasSection) {r s : ℝ} (hr : 0 < r)
    (hu : B.PshOn u {z | r ≤ p.ψ z ∧ p.ψ z ≤ s})
    (b : ℝ) {M : WithBot ℝ}
    (h₁ : ∀ z, p.ψ z = r → p.tilt u b z ≤ M)
    (h₂ : ∀ z, p.ψ z = s → p.tilt u b z ≤ M)
    (hl : r ≤ p.ψ y) (hh : p.ψ y ≤ s) : p.tilt u b y ≤ M := by
  let K := {z | r ≤ p.ψ z ∧ p.ψ z ≤ s}
  let F := p.tilt u b
  have hc : IsCompact K := p.compact_band r s
  have h : UpperSemicontinuousOn F K := p.upper hu b
  have hy : y ∈ K := ⟨hl,hh⟩
  obtain ⟨a,ha,hma⟩ := h.exists_isMaxOn ⟨y,hy⟩ hc
  have hk := h.isCompact_inter_preimage_Ici hc (F a)
  obtain ⟨z,⟨hz,haz⟩,hmz⟩ := hk.exists_isMaxOn ⟨a,ha,le_refl (F a)⟩ p.continuous.continuousOn
  have hw : F a ≤ F z := haz
  refine (hma hy).trans (hw.trans ?_)
  rcases hz.1.eq_or_lt with e|e
  · exact h₁ z e.symm
  rcases hz.2.eq_or_lt with f|f
  · exact h₂ z f
  have hK : K ∈ 𝓝 z := by
    filter_upwards [p.continuous.continuousAt.eventually (Ioi_mem_nhds e),
      p.continuous.continuousAt.eventually (Iio_mem_nhds f)] with t ht ht' using
      ⟨le_of_lt ht,le_of_lt ht'⟩
  have hm : IsLocalMax F z := by
    filter_upwards [hK] with t ht using (hma ht).trans hw
  obtain ⟨t,⟨ht,hp⟩,hk'⟩ := ((p.contact hn (hr.trans e) (hu z hz) hm).and_eventually
    (eventually_mem_set.mpr hK)).exists
  exact (hp.not_ge (hmz (show t ∈ K ∩ F ⁻¹' Ici (F a) from ⟨hk',hw.trans_eq ht.symm⟩))).elim

end Gauge

end
end ANNS.ChapterV.Affine
