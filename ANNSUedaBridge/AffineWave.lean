module

public import ANNSUedaBridge.AffineGraphs

/-! # ANNS V.4.10. Two independent holomorphic probes of an affine level. -/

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

variable {x : X}

theorem re_psh {f : X → ℂ} (hf : A.Good f x) :
    A.PshAt (Plane.ofReal fun t => (f t).re) x := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp hf.near
  exact ((lemma_2_84 ho).mp (fun y hy => (show A.Good f y from hU hy).real_pluri)).1 x hx

theorem re_max {f : X → ℂ} (hf : A.Good f x) (hm : IsLocalMax (fun z => (f z).re) x) :
    ∀ᶠ z in 𝓝 x, f z = f x := by
  have h := (re_psh hf).local_maximum (show IsLocalMax (Plane.ofReal fun z => (f z).re) x from
    hm.mono fun _ h => WithBot.coe_le_coe.mpr h)
  have e : ∀ᶠ z in 𝓝 x, (f z).re = (f x).re := h.mono fun _ h' => WithBot.coe_inj.mp h'
  have g : A.Good (fun _ => f x) x := analyticAt_const
  exact (hf.real_unique_near g e).mono fun _ t => sub_left_inj.mp t


variable {D : Bundle A B J} {i j : J} {x : X} {y : Y}
namespace Gauge
variable {p : Gauge D}
namespace Patch
variable (P : Patch p)

theorem wave_active [PreconnectedSpace X] (hn : ¬ D.HasSection) (hx : x ∈ P.V)
    {d : ℂ} (hd : d ≠ 0) : ¬ ∀ᶠ t in 𝓝 x, P.wave x d t = P.wave x d x := by
  intro h
  apply P.active hn hx
  filter_upwards [h] with t ht
  exact sub_left_inj.mp (mul_left_cancel₀ hd ht)

theorem normalize (hy : D.π y ∈ P.V) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c * p.q P.i y = (p.ψ y : ℂ) := by
  rw [p.local_value (P.inside hy)]
  exact norm_support _

theorem radial [PreconnectedSpace X] (hn : ¬ D.HasSection) (hy : D.π y ∈ P.V)
    (hp : 0 < p.ψ y) :
    ∃ (L : X → Y) (f : X → ℂ), L (D.π y) = y ∧ A.RegularAt B L (D.π y) ∧
      A.Good f (D.π y) ∧ f (D.π y) = 0 ∧
      (¬ ∀ᶠ z in 𝓝 (D.π y), f z = f (D.π y)) ∧
      ∀ᶠ z in 𝓝 (D.π y), p.ψ (L z) = p.ψ y + 2 * (f z).re := by
  obtain ⟨c,hc,he⟩ := P.normalize hy
  let f := P.wave (D.π y) (conj c)
  have hg : A.Good f (D.π y) := P.wave_good hy _ _
  have hz : f (D.π y) = 0 := P.wave_zero _ _
  obtain ⟨L,hL,hR,hE⟩ := P.graphs hy hc he hg hz
  refine ⟨L,f,hL,hR,hg,hz,P.wave_active hn hy (norm_ne_zero_iff.mp
    (by rw [Complex.norm_conj,hc];exact one_ne_zero)),?_⟩
  have ht : ContinuousAt (fun t => p.ψ y + 2 * (f t).re) (D.π y) :=
    continuousAt_const.add (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hg.continuousAt))
  filter_upwards [hE,ht.eventually (Ioi_mem_nhds (show 0 < p.ψ y + 2 * (f (D.π y)).re
    by simpa [hz] using hp))] with z h hpos
  have e : (p.ψ y : ℂ) + f z + conj (f z) = ↑(p.ψ y + 2 * (f z).re) := by
    apply Complex.ext <;> simp
    ring
  rw [h,e,Complex.norm_real,Real.norm_of_nonneg (le_of_lt hpos)]

end Patch
end Gauge

end
end ANNS.ChapterV.Affine
