module

public import ANNSUedaBridge.FormalModelCompare
public import ANNSUedaBridge.FormalPullSheaf

/-! # ANNS IV.7.4. The formal neighborhood of the non-torsion suspension. -/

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


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open ANNS.ChapterIII.SmallCycles SmoothCurve
open Infinitesimal Ueda.Formal Ueda.Geometry
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}
variable {p : S.center}

def pointModel (ha : Aperiodic S.μ) (n : ℕ) (p : S.center) :
    PointRing (E := ℂ × ℂ) S.model.center n (S.centerEquiv p) ≃+*
      PointRing (E := ℂ × ℂ) S.center n p :=
  S.localModelEquiv (S.approx ha n) (S.chart_cover p.val).choose_spec n

include hu in
theorem pointModel_local (n : ℕ) :
    LocallyRealized S.centerEquiv n (S.pointModel ha n) := by
  intro p
  obtain ⟨i,hi⟩ := S.chart_cover p.val
  let B := S.approx ha n
  refine ⟨S.stripLift S.model i B.e,S.model.stripLift S i B.e.symm,?_⟩
  filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
    ((S.chart i).open_source.mem_nhds hi)] with q hq
  change q.val ∈ (S.chart i).source at hq
  have he : S.pointModel ha n q = S.localModelEquiv B hq n :=
    S.independent_jet hu ha hq (S.chart_cover q.val).choose_spec n
  refine ⟨S.toModel B hq,S.fromModel B hq,rfl,rfl,?_⟩
  rw [he]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- The formal isomorphism from the suspension to its normal-bundle model.
Only finite changes of coordinates must be convergent. -/
def formalIso (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) :
    TowerIso S.center S.model.center where
  base := S.centerEquiv
  atPoint := S.pointModel ha
  natural m n h p s := by
    have hi := (S.chart_cover p.val).choose_spec
    exact ((S.toModel (S.approx ha n) hi).natural h s).trans
      (S.compare_jet hu ha hi hi h _)
  local_maps := S.pointModel_local hu ha

theorem formalIso_over (t) :
    ((S.formalIso hu ha).base ⟨S.zeroSection t,S.zero_mem t⟩).val =
      S.model.zeroSection t := congrArg S.model.zeroSection (S.down_zero t)

end Data

end
end ANNS.ChapterIV.Suspension
