module

public import ANNS.ChapterIII.KazamaPuncturedAtlas
public import ANNS.ChapterIII.PullbackChart

/-! # ANNS III.2.203. Product coordinates on the punctured suspension as admitted manifold charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.Punctured

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule
open OpenModel
set_option maxRecDepth 5700

theorem exists_point : Nonempty (M A hu) :=
  ⟨⟨π A hu (1,1),(domain_iff A hu circular_star (x:=(1,1)) one_ne_zero).mpr one_ne_zero⟩⟩

def incl : OpenPartialHomeomorph (M A hu) (Total A hu) :=
  (M A hu).openPartialHomeomorphSubtypeCoe (exists_point A hu)

theorem incl_source : (incl A hu).source = univ :=
  Opens.openPartialHomeomorphSubtypeCoe_source _ _

theorem incl_target : (incl A hu).target = (M A hu : Set (Total A hu)) := by
  ext y
  constructor
  · intro h
    have p := ((incl A hu).symm y).property
    exact (congrArg (fun t => t ∈ M A hu) ((incl A hu).right_inv h)).mp p
  intro h
  exact (incl A hu).map_source (x:=⟨y,h⟩) (by rw [incl_source];trivial)

theorem inverse_incl (v : Total A hu) (h : v ∈ (incl A hu).target) :
    (atlas A hu).RegularAt (model A hu) (incl A hu).symm v := by
  apply (Atlas.to_open_iff (M A hu) (incl A hu).symm).mpr
  refine ((atlas A hu).identity v).congr ?_
  filter_upwards [(incl A hu).open_target.eventually_mem h] with y hy
  exact ((incl A hu).right_inv hy).symm

def chart (C : Cell a) : OpenPartialHomeomorph (M A hu) (H 2) :=
  (incl A hu).trans (localChart A hu C).e

theorem chart_admitted (C : Cell a) : (model A hu).Admits ⟨2,chart A hu C⟩ :=
  Atlas.pull_chart (incl A hu) (fun y _ =>
    ((atlas A hu).open_embedding (M A hu)).immersion.regular y)
    (inverse_incl A hu) (admits A hu C)

theorem chart_opens (C : Cell a) :
    (chart A hu C).source = (inside (M A hu) (region A hu C) : Set (M A hu)) := by
  rw [chart,OpenPartialHomeomorph.trans_source,incl_source,univ_inter]
  rfl

variable (C : Cell a) (hC : region A hu C ≤ M A hu)

include hC in
theorem in_target {t : H 2} (h : coords t ∈ C.D) :
    t ∈ (chart A hu C).target := by
  refine ⟨h,?_⟩
  rw [incl_target]
  exact hC (in_region A hu C h)

include hC in
theorem inverse_val {t : H 2} (h : coords t ∈ C.D) :
    ((chart A hu C).symm t).val = π A hu (coords t) :=
  (incl A hu).right_inv (show π A hu (coords t) ∈ (incl A hu).target by
    rw [incl_target]
    exact hC (in_region A hu C h))

include hC in
theorem target_eq : (chart A hu C).target = coords ⁻¹' C.D :=
  Set.Subset.antisymm (fun _ h => h.1) (fun _ h => in_target A hu C hC h)

end ANNS.ChapterIII.Kazama.Suspension.Punctured
