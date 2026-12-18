module

public import Oka.Cusp
public import Oka.SubspaceGrauert

/-! The finite normalization map of the cusp and its coherent direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cusp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Third Second FiniteMap Intrinsic Transfer SiteSections AnalyticSheaf

abbrev line : Set ℂ := univ

def point (t : ℂ) : curve := ⟨param t,param_mem t⟩

theorem ratio_continuous {z : ℂ × ℂ} (hz : z ∈ curve) :
    Tendsto ratio (𝓝[curve] z) (𝓝 (ratio z)) := by
  by_cases h : z.1 = 0
  · have e := right hz
    rw [show ratio z = 0 by simp [ratio,h],param_zero] at e
    rw [← e,show ratio 0 = 0 by simp [ratio]]
    exact tends
  · exact (ratio_analytic ⟨hz,h⟩).continuousAt.continuousWithinAt

def homeo : line ≃ₜ curve where
  toFun t := point t.val
  invFun z := ⟨ratio z.val,mem_univ _⟩
  left_inv t := Subtype.ext (left t.val)
  right_inv z := Subtype.ext (right z.property)
  continuous_toFun := (show Continuous (fun t : line => param t.val) from
    (continuous_iff_continuousAt.mpr (fun t => (param_analytic t).continuousAt)).comp
      continuous_subtypeVal).subtype_mk _
  continuous_invFun := (show Continuous (fun z : curve => ratio z.val) from
    continuousOn_iff_continuous_domRestrict.mp (fun _ hz => ratio_continuous hz)).subtype_mk _

theorem finite : FiniteOn param line curve where
  maps := fun _ _ => param_mem _
  proper := homeo.isProperMap
  finite p _ := (Set.finite_singleton (ratio p)).subset fun t ht =>
    show t = ratio p from (left t).symm.trans (congrArg ratio ht.2)
  space := fun _ _ => ⟨0,Fin.elim0,fun i => i.elim0,by simp [line]⟩
  hol := fun x _ => ⟨param,param_analytic x,Eventually.of_forall fun _ _ => rfl⟩

theorem curve_coherent : Coherent (structureOn (ℂ × ℂ) curve)
    (weakHolomorphic (ℂ × ℂ) curve) :=
  oka_third_flat _ _ (fun p _ => analytic p)

/-- The normalization map is a test of the singular-target version of the theorem. -/
theorem direct_coherent (q : ℕ) : Coherent (structureOn (ℂ × ℂ) curve)
    (finite.derivedSubspaceImage q (SheafOfModules.unit (structureOn ℂ line))) :=
  finite.subspace_grauert (fun p _ => analytic p) q
    (structure_coherent ℂ line finite.space)

end Oka.Cusp
