module

public import ANNS.ChapterIII.ToroidalPeriods
public import Mathlib.Analysis.Complex.CoveringMap

/-! # ANNS III.2.202. A discrete period lattice and the quotient covering of the suspension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

abbrev downstairs (x : E) : Ω := ⟨expPair x,exp_mem x⟩

theorem exp_cont : Continuous expPair := continuous_iff_continuousAt.mpr fun x =>
  (exp_analytic x).continuousAt

theorem exp_quotient : IsOpenQuotientMap downstairs :=
  ⟨fun z => ⟨logPair z.val,Subtype.ext (exp_log z.property)⟩,exp_cont.subtype_mk _,
    (Complex.isOpenMap_exp.prodMap Complex.isOpenMap_exp).subtype_mk _⟩

theorem exp_inj : IsLocallyInjective expPair := by
  intro x
  obtain ⟨U,hU,hx,hi⟩ := Complex.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective x.1
  obtain ⟨V,hV,hy,hj⟩ := Complex.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective x.2
  refine ⟨U ×ˢ V,hU.prod hV,⟨hx,hy⟩,?_⟩
  intro z hz w hw h
  exact Prod.ext (hi hz.1 hw.1 (Subtype.ext (congrArg Prod.fst h)))
    (hj hz.2 hw.2 (Subtype.ext (congrArg Prod.snd h)))

variable (A : Windows a) (θ : ℝ)

theorem proj_quotient : IsOpenQuotientMap (proj A θ) :=
  (quotient_map A (phase_norm θ) circular_star).comp exp_quotient

theorem proj_inj : IsLocallyInjective (proj A θ) := by
  intro x
  obtain ⟨U,hU,hx,hi⟩ := exp_inj x
  obtain ⟨C,hC⟩ := charts_above A (exp_mem x).1
  refine ⟨U ∩ expPair ⁻¹' C.D,hU.inter (C.op.preimage exp_cont),⟨hx,hC⟩,?_⟩
  intro z hz w hw h
  exact hi hz.1 hw.1 (C.inj A (phase_norm θ) hz.2 hw.2 (congrArg Subtype.val h))

theorem proj_eq_mem : proj A θ x = proj A θ y ↔ y + -x ∈ (periods a θ).range := by
  rw [proj_eq]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,by abel⟩
  rintro ⟨k,hk⟩
  exact ⟨k,by rw [hk]; abel⟩

include A in
theorem discrete : IsDiscrete ((periods a θ).range : Set E) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro y hy
  obtain ⟨U,hU,hx,hi⟩ := proj_inj A θ y
  have h (z : E) (hz : z ∈ (periods a θ).range) : proj A θ 0 = proj A θ z := by
    simpa only [proj_eq_mem,neg_zero,add_zero] using hz
  exact ⟨U,hU,Set.Subset.antisymm (fun z hz => hi hz.1 hx ((h z hz.2).symm.trans (h y hy)))
    (singleton_subset_iff.mpr ⟨hx,hy⟩)⟩

theorem covering : IsAddQuotientCoveringMap (proj A θ) (periods a θ).range :=
  (proj_quotient A θ).isQuotientMap.isAddQuotientCoveringMap_of_addSubgroup
    _ (discrete A θ) (fun {_ _} => proj_eq_mem A θ)

end ANNS.ChapterIII.Kazama.Toroidal
