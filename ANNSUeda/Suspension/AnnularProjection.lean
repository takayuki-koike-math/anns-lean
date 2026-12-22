module

public import ANNSUeda.Suspension.AnnularCover

/-! # ANNS IV.7. The quotient projection is open and holomorphic on the punctured plane. -/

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
variable {ε : ℝ} {ζ ξ : ℂ}

theorem projection_cont (hz : ζ ≠ 0) : ContinuousAt S.projection ζ := by
  obtain ⟨g,hg,_,hu⟩ := log_local (z := logarithm ζ)
  rw [cyl_log hz] at hg hu
  apply (S.lattice.local_homeomorph.continuous.continuousAt.comp hg.continuousAt).congr
  filter_upwards [hu] with v hv
  exact (S.proj_cyl (g v)).symm.trans (congrArg S.projection hv)

theorem projection_open {D : Set ℂ} (ho : IsOpen D) (h : ∀ z ∈ D,z ≠ 0) :
    IsOpen (S.projection '' D) := by
  have he : S.projection '' D = S.base '' (cyl ⁻¹' D) := by
    ext t
    constructor
    · rintro ⟨ζ,hz,rfl⟩
      exact ⟨logarithm ζ,by rwa [mem_preimage,cyl_log (h _ hz)],rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,hz,S.proj_cyl _⟩
  rw [he]
  exact S.lattice.local_homeomorph.isOpenMap _ (ho.preimage (by unfold cyl;fun_prop))

theorem projection_hol (hz : ζ ≠ 0) :
    let _ := S.lattice.chartedSpace
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ S.projection ζ := by
  let _ := S.lattice.chartedSpace
  obtain ⟨g,hg,_,hu⟩ := log_local (z := logarithm ζ)
  rw [cyl_log hz] at hg hu
  apply ((Translation.hol S.lattice (g ζ)).comp ζ hg.contDiffAt.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [hu] with v hv
  exact (congrArg S.projection hv.symm).trans (S.proj_cyl _)

end Data

end
end ANNS.ChapterIV.Suspension
