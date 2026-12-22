module

public import ANNSUedaBridge.DynamicsSiegel
public import ANNSUeda.Suspension.PeriodicLinear

/-! # ANNS III.3.10 and III.3.16. Passing between (251) and the inverse coordinate -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


open SmallCycles
variable {θ : ℝ}


theorem inverse_equation (ha : AnalyticAt ℂ f 0) (hz : f 0 = 0)
    (v : Linearizing f μ h) : ∃ b, Koenigs.Schroeder f μ b := by
  obtain ⟨b,rfl⟩ := local_coordinate v
  have t : Tendsto b.e.symm (𝓝 0) (𝓝 0) := by
    simpa only [b.symm_zero] using (b.e.symm.continuousAt b.target).tendsto
  have t' : Tendsto (fun z => μ * b.e.symm z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using t.const_mul μ
  have u : b.multiplier = 1 := v.first
  have hi : deriv b.e.symm 0 = 1 := by rw [Koenigs.inverse_derivative,u,inv_one]
  obtain ⟨k,hk⟩ := Germ.represents (b.inverse _ b.target) b.symm_zero (hi.trans_ne one_ne_zero)
  have tf : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [hz] using ha.continuousAt.tendsto
  refine ⟨k,by rw [Germ.multiplier,hk,hi],?_⟩
  filter_upwards [t.eventually v.equation,b.e.open_target.mem_nhds b.target,
    t' (b.e.open_source.mem_nhds b.zero),tf (b.e.open_target.mem_nhds b.target)] with z e he hm hf
  rw [b.e.right_inv he] at e
  rw [hk]
  exact b.e.injOn (b.e.map_target hf) hm ((b.e.right_inv hf).trans e)

theorem linearizable_iff (G : Germ) :
    G.Linearizable ↔ ∃ h, Linearizing G.e G.multiplier h := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨_,Koenigs.Schroeder.inverse (b:=b) hb (G.regular _ G.zero) G.fixed⟩
  rintro ⟨h,v⟩
  exact inverse_equation (G.regular _ G.zero) G.fixed v

theorem siegel_germ (G : Germ) (h : ANNS.ChapterI.Diophantine θ)
    (he : G.multiplier = rot θ) : G.Linearizable :=
  (linearizable_iff G).mpr ((theorem_3_10_ii (G.regular _ G.zero) G.fixed rfl h
    (he.trans (rot_real θ))).imp fun _ w => w.1)

theorem torsion_iff (G : Germ) (hn : 0 < n) (h : G.multiplier ^ n = 1) :
    (∃ g, Linearizing G.e G.multiplier g) ↔ (G.e : ℂ → ℂ)^[n] =ᶠ[𝓝 0] id := by
  rw [← linearizable_iff]
  exact ⟨fun u => G.iterate_id u h,fun e => G.periodic_linearizes ⟨n,hn,e⟩⟩

end
end ANNS.ChapterIII.Dynamics
