module

public import ANNSUedaBridge.AffineWave

/-! # ANNS V.4.10. The second probe remains on the outer side and meets the open end. -/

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

theorem tangent_estimate (r : ℝ) (z : ℂ) :
    r ≤ ‖(r : ℂ) + -z + conj z‖ ∧
    (‖(r : ℂ) + -z + conj z‖ = r → z.im = 0) := by
  constructor
  · simpa using Complex.re_le_norm ((r : ℂ) + -z + conj z)
  intro he
  have e := Complex.sq_norm ((r : ℂ) + -z + conj z)
  rw [he,Complex.normSq_apply] at e
  simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.conj_re,
    Complex.add_im,Complex.neg_im,Complex.ofReal_im,Complex.conj_im] at e
  nlinarith [sq_nonneg z.im]

variable {D : Bundle A B J} {i j : J} {x : X} {y : Y}
namespace Gauge
variable {p : Gauge D}
namespace Patch
variable (P : Patch p)

theorem exterior [PreconnectedSpace X] (hn : ¬ D.HasSection) (hy : D.π y ∈ P.V) :
    ∃ L : X → Y, L (D.π y) = y ∧ A.RegularAt B L (D.π y) ∧
      (∀ᶠ z in 𝓝 (D.π y), p.ψ y ≤ p.ψ (L z)) ∧
      ∃ᶠ z in 𝓝 (D.π y), p.ψ y < p.ψ (L z) := by
  obtain ⟨c,hc,he⟩ := P.normalize hy
  let f := P.wave (D.π y) (conj c)
  have hg : A.Good f (D.π y) := P.wave_good hy _ _
  have hz : f (D.π y) = 0 := P.wave_zero _ _
  obtain ⟨L,hL,hR,hE⟩ := P.graphs hy hc he hg.negative (by simp [hz])
  refine ⟨L,hL,hR,?_,?_⟩
  · filter_upwards [hE] with z h
    rw [h]
    exact (tangent_estimate _ _).1
  intro hl
  have hk : A.AntiholomorphicAt f (D.π y) := by
    apply hg.congr
    filter_upwards [hl,hE] with z h e
    have hv := tangent_estimate (p.ψ y) (f z)
    have hi := hv.2 (le_antisymm (e ▸ le_of_not_gt h) hv.1)
    change f z = conj (f z)
    apply Complex.ext <;> simp [hi]
  exact P.wave_active hn hy (d := conj c) (norm_ne_zero_iff.mp
    (by rw [Complex.norm_conj,hc];exact one_ne_zero)) (hg.constant_near hk)

end Patch
end Gauge

end
end ANNS.ChapterV.Affine
