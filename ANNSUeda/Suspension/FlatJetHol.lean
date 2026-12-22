module

public import ANNSUeda.Suspension.FlatJetAgreement

/-! # ANNS IV.7. Holomorphic periodic coefficients for the truncated jet. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}
open SmoothCurve
variable {k : ℕ}

namespace FlatJet
variable {S} (L : FlatJet S k) {i j : L.J}

theorem regular_input (r : ℕ) (hz : z ∈ S.strip) (hi : L.patch i z) :
    ContDiffAt ℂ ∞ (L.coord i z ∘ (S.f : ℂ → ℂ)^[r]) 0 := by
  have hl : AnalyticAt ℂ (L.coord i z) ((S.f : ℂ → ℂ)^[r] 0) := by
    rw [iterate_fixed (show S.f 0 = 0 from S.germ.fixed) r]
    exact L.hol hz hi
  exact (hl.comp (S.germ.iterate_analytic r)).contDiffAt

theorem coefficient_hol (r : ℕ) (hz : z ∈ S.strip) :
    ContDiffAt ℂ 1 (L.coefficient r) z := by
  obtain ⟨i,hi⟩ := L.available hz
  let g := fun p : ℂ × ℂ => (p.1,(S.f : ℂ → ℂ)^[r] p.2)
  have hg : ContDiffAt ℂ ∞ g (z,0) :=
    contDiffAt_fst.prodMk ((S.germ.iterate_analytic r).contDiffAt.comp (f := Prod.snd) (z,(0:ℂ)) contDiffAt_snd)
  have hr : ContDiffAt ℂ ∞ (L.B.coord i ∘ S.point) (g (z,0)) := by
    rw [show g (z,0) = (z,0) from Prod.ext rfl (S.germ.iterate_fixed_zero r)]
    exact L.regular hz hi
  let F := fun p => L.twist i z * (L.B.coord i ∘ S.point) (g p)
  have hf : ContDiffAt ℂ ∞ F (z,0) := contDiffAt_const.mul (hr.comp _ hg)
  have hp : ContDiffAt ℂ ∞ (fun u : ℂ => (u,(0:ℂ))) z :=
    contDiffAt_id.prodMk contDiffAt_const
  have hv := (Jet.vertical_smooth hf k).comp (f := fun u : ℂ => (u,(0:ℂ))) z hp
  have ht := (S.point_hol (S.middle hz)).continuousAt
  apply (hv.of_le (by simp)).congr_of_eventuallyEq
  filter_upwards [S.open_strip.mem_nhds hz,L.locally hz hi,hp.continuousAt
    (ht ((L.B.isOpen i).mem_nhds hi))] with v hm he hy
  rw [L.coefficient_eq r hm (i := i) hy]
  unfold coord
  rw [he]
  rfl

theorem period (r : ℕ) (hz : z ∈ S.strip) (ht : z+1 ∈ S.strip) :
    L.coefficient r (z+1) = L.coefficient r z := by
  have he : ∀ᶠ t in 𝓝 (0:ℂ), S.point (z+1,t) = S.point (z,t) := by
    filter_upwards [S.f.open_source.mem_nhds S.germ.zero] with w hw
    exact (S.point_eq (p := (z+1,w)) (q := (z,w)) ⟨ht,hw⟩ ⟨hz,hw⟩).mpr
      ⟨by simp [S.one],.inl ⟨by simp,rfl⟩⟩
  obtain ⟨i,hi⟩ := L.available hz
  have h0 := he.self_of_nhds
  have hi' : L.patch i (z+1) := by unfold patch;rw [h0];exact hi
  have htw : L.twist i (z+1) = L.twist i z := by
    unfold twist factor Data.index
    simp only [h0,Complex.add_im,Complex.one_im,add_zero]
  have e : L.coord i (z+1) ∘ (S.f : ℂ → ℂ)^[r] =ᶠ[𝓝 (0:ℂ)]
      L.coord i z ∘ (S.f : ℂ → ℂ)^[r] := by
    filter_upwards [(S.germ.iterate_tendsto r).eventually he] with w hw
    simp only [comp_apply,coord,htw,show S.point (z+1,(S.f : ℂ → ℂ)^[r] w) = _ from hw]
  rw [L.coefficient_eq r ht hi',L.coefficient_eq r hz hi]
  exact (e.iteratedDeriv k).eq_of_nhds

end FlatJet

end Data

end
end ANNS.ChapterIV.Suspension
