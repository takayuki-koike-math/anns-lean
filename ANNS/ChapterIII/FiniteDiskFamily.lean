module

public import ANNS.ChapterIII.BarrierMaximum

/-! # ANNS III.2.90. A compact incidence set over the closed unit disk, with analytic sections only over punctured interior points. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

variable {K : Set (ℂ × H n)} {p : ℂ × H n}

def boundary (K : Set (ℂ × H n)) := K ∩ {p | ‖p.1‖ = 1}

structure DiskFamily (K : Set (ℂ × H n)) : Prop where
  compact : IsCompact K
  bound : ∀ p ∈ K,‖p.1‖ ≤ 1
  onto : ∀ t : ℂ,‖t‖ ≤ 1 → ∃ y,(t,y) ∈ K
  central : ∀ y,(0,y) ∈ K → y = 0
  lift : ∀ p ∈ K,p.1 ≠ 0 → ‖p.1‖ < 1 →
    ∃ γ : ℂ → H n,AnalyticAt ℂ γ p.1 ∧ γ p.1 = p.2 ∧ ∀ᶠ t in 𝓝 p.1,(t,γ t) ∈ K

namespace DiskFamily

variable (Hk : DiskFamily K)
include Hk

theorem boundary_compact : IsCompact (boundary K) :=
  Hk.compact.inter_right (isClosed_eq continuous_fst.norm continuous_const)

theorem boundary_mem : (boundary K).Nonempty := by
  obtain ⟨y,hy⟩ := Hk.onto 1 (norm_one.le)
  exact ⟨(1,y),hy,norm_one⟩

theorem center : ((0,0) : ℂ × H n) ∈ K := by
  obtain ⟨y,hy⟩ := Hk.onto 0 (by simp)
  rwa [Hk.central y hy] at hy

theorem center_near {W : Set (H n)} (hw : W ∈ 𝓝 0) :
    ∃ (z : ℂ) (y : H n),z ≠ 0 ∧ y ∈ W ∧ (z,y) ∈ K := by
  obtain ⟨V,hs,ho,h0⟩ := _root_.mem_nhds_iff.mp hw
  let L := K ∩ Prod.snd ⁻¹' Vᶜ
  have hc : IsClosed (Prod.fst '' L) :=
    ((Hk.compact.inter_right (ho.isClosed_compl.preimage continuous_snd)).image
      continuous_fst).isClosed
  have hn : (0 : ℂ) ∈ (Prod.fst '' L)ᶜ := by
    rintro ⟨⟨z,y⟩,⟨hk,hy⟩,e⟩
    change z = 0 at e
    subst z
    exact hy ((Hk.central y hk).symm ▸ h0)
  obtain ⟨z,hz,hz',hz''⟩ := ((eventually_mem_nhdsWithin (a := (0:ℂ)) (s := ({0} : Set ℂ)ᶜ)).and
    (Eventually.filter_mono nhdsWithin_le_nhds
      ((hc.isOpen_compl.eventually_mem hn).and
        (isOpen_ball.eventually_mem (show (0:ℂ) ∈ ball 0 1 from mem_ball_self one_pos))))).exists
  obtain ⟨y,hy⟩ := Hk.onto z (by rw [mem_ball,dist_zero_right] at hz''; exact hz''.le)
  exact ⟨z,y,hz,hs (by_contra fun hn' ↦ hz' ⟨(z,y),⟨hy,hn'⟩,rfl⟩),hy⟩

end DiskFamily

end ANNS.ChapterIII.Plurisubharmonic.Maximum
