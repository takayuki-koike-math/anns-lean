module

public import ANNS.ChapterIII.RiemannMapInvolution

/-! # ANNS III.2.176. Normalized univalent functions on a plane domain. -/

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

structure Candidate (U : Set ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f U
  maps : MapsTo f U unit
  inj : InjOn f U
  zero : f a = 0

theorem normalize (ha : a ∈ U) (hf : AnalyticOnNhd ℂ f U) (hm : MapsTo f U unit)
    (hi : InjOn f U) : Candidate U a (flip (f a) ∘ f) :=
  ⟨fun _ hx => (flip_analytic (hm ha) _ (hm hx)).comp (hf _ hx),
    fun _ hx => flip_mem (hm ha) (hm hx), (flip_inj (hm ha)).comp hi hm,flip_self _⟩

theorem Candidate.ne (h : Candidate U a f) (ha : a ∈ U) (hb : b ∈ U)
    (hne : b ≠ a) : f b ≠ 0 :=
  fun e => hne (h.inj hb ha (e.trans h.zero.symm))

theorem Candidate.pos (h : Candidate U a f) (ha : a ∈ U) (hb : b ∈ U)
    (hne : b ≠ a) : 0 < ‖f b‖ :=
  norm_pos_iff.mpr (h.ne ha hb hne)

theorem Candidate.lt_one (h : Candidate U a f) (hb : b ∈ U) : ‖f b‖ < 1 :=
  inside.mp (h.maps hb)

end ANNS.ChapterIII.Uniformization
