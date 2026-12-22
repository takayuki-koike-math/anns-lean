module

public import ANNSUedaBridge.AffineExterior
public import ANNS.ChapterIII.StrictTube

/-! # ANNS V.4.10. An interior contact propagates to a strictly larger level. -/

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

def tilt (u : Y → WithBot ℝ) (b : ℝ) : Y → WithBot ℝ :=
  u + Plane.ofReal (fun z => -b * p.ψ z)

theorem upper {K : Set Y} (hu : B.PshOn u K) (b : ℝ) :
    UpperSemicontinuousOn (p.tilt u b) K :=
  upper_add hu.upper (Plane.upper_iff.mpr
    (continuous_const.mul p.continuous).continuousOn.upperSemicontinuousOn)

theorem radial_psh (hu : B.PshAt u y) (b : ℝ)
    {L : X → Y} (hl : L x = y) (hr : A.RegularAt B L x)
    {f : X → ℂ} (hg : A.Good f x)
    (he : ∀ᶠ z in 𝓝 x, p.ψ (L z) = p.ψ y + 2 * (f z).re) :
    A.PshAt (p.tilt u b ∘ L) x := by
  have h₁ : A.PshOn (u ∘ L) {x} := by
    rintro t (rfl : t = x)
    exact (show B.PshAt u (L t) from hl.symm ▸ hu).comp hr
  let G := fun z => (-(b : ℂ)) * ((p.ψ y : ℂ) + 2 * f z)
  have hc (c : ℂ) : A.Good (fun _ => c) x := analyticAt_const
  have hG : A.Good G x := (hc _).smul ((hc _).add ((hc _).smul hg))
  have h₂ : A.PshOn (Plane.ofReal fun z => (G z).re) {x} := by
    rintro t (rfl : t = x)
    exact re_psh hG
  apply (h₁.add h₂ x rfl).congr
  filter_upwards [he] with z hz
  change u (L z) + (↑(G z).re : WithBot ℝ) = u (L z) + ↑(-b * p.ψ (L z))
  simp [G,hz,Complex.mul_re]

/-- No global leaf or leaf extension is needed. At an interior maximum the
radial probe keeps the tilted function equal to its peak, whereas Ψ must take
strictly larger values arbitrarily close to the contact. -/
theorem contact [PreconnectedSpace X] (hn : ¬ D.HasSection) (hy : 0 < p.ψ y)
    (hu : B.PshAt u y) {b : ℝ} (hm : IsLocalMax (p.tilt u b) y) :
    ∃ᶠ z in 𝓝 y, p.tilt u b z = p.tilt u b y ∧ p.ψ y < p.ψ z := by
  obtain ⟨P,hP⟩ := p.patches (D.π y)
  obtain ⟨L,f,hl,hr,hg,hz,hf,he⟩ := P.radial hn hP hy
  have ht : Tendsto L (𝓝 (D.π y)) (𝓝 y) := by
    have h : Tendsto L (𝓝 (D.π y)) (𝓝 (L (D.π y))) := hr.1
    rwa [hl] at h
  have hd : IsLocalMax (p.tilt u b ∘ L) (D.π y) := by
    filter_upwards [ht.eventually hm] with t e
    rw [comp_apply,comp_apply,hl]
    exact e
  have hc := (p.radial_psh hu b hl hr hg he).local_maximum hd
  intro he'
  apply hf
  apply re_max hg
  filter_upwards [ht.eventually he',he,hc] with t h t' e
  rw [comp_apply,comp_apply,hl] at e
  have hh : p.ψ (L t) ≤ p.ψ y := le_of_not_gt fun a => h ⟨e,a⟩
  change (f t).re ≤ (f (D.π y)).re
  rw [hz,Complex.zero_re]
  linarith

end Gauge

end
end ANNS.ChapterV.Affine
