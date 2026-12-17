module

public import ANNS.ChapterIII.ComplexTangent
public import ANNS.ChapterIII.HolomorphicSections
public import ANNS.ChapterII.RingedReconstructManifold

/-! # ANNS III.2.1–2. Charts with dimension varying across components -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

/-- No dimension or connectedness assumption on X. -/
structure Chart (X : Type) [TopologicalSpace X] where
  dim : ℕ
  e : OpenPartialHomeomorph X (H dim)

namespace Chart

variable {x : X} {a : Chart X} {b : Chart Y} {c : Chart Z} {F : X → Y} {G : Y → Z}

def coord (a : Chart X) (b : Chart Y) (F : X → Y) : H a.dim → H b.dim :=
  b.e ∘ F ∘ a.e.symm

/-- This condition is local to the two chosen charts, at points of their sources. -/
def RegularAt (a : Chart X) (b : Chart Y) (F : X → Y) (x : X) : Prop :=
  ContinuousAt F x ∧ AnalyticAt ℂ (coord a b F) (a.e x)

theorem coord_at (ha : x ∈ a.e.source) :
    coord a b F (a.e x) = b.e (F x) := by rw [coord,Function.comp_apply,Function.comp_apply,a.e.left_inv ha]

theorem RegularAt.comp (hg : RegularAt b c G (F x)) (hf : RegularAt a b F x)
    (ha : x ∈ a.e.source) (hb : F x ∈ b.e.source) :
    RegularAt a c (G ∘ F) x := by
  refine ⟨hg.1.comp hf.1,?_⟩
  have h : AnalyticAt ℂ (coord b c G) (coord a b F (a.e x)) := by
    rw [coord_at ha]
    exact hg.2
  apply (h.comp hf.2).congr
  filter_upwards [(a.e.tendsto_symm ha).eventually
    (hf.1.eventually (b.e.eventually_left_inverse hb))] with z hz
  simp only [coord,Function.comp_apply,hz]

theorem identity (ha : x ∈ a.e.source) : RegularAt a a id x := by
  refine ⟨continuousAt_id,analyticAt_id.congr ?_⟩
  filter_upwards [a.e.open_target.mem_nhds (a.e.map_source ha)] with z hz
  exact (a.e.right_inv hz).symm

theorem RegularAt.congr (hf : RegularAt a b F x) (ha : x ∈ a.e.source) {K : X → Y}
    (he : F =ᶠ[𝓝 x] K) : RegularAt a b K x := by
  refine ⟨hf.1.congr_of_eventuallyEq he.symm,hf.2.congr ?_⟩
  filter_upwards [(a.e.tendsto_symm ha).eventually he] with z hz
  exact congrArg b.e hz

theorem RegularAt.near (hf : RegularAt a b F x) (hc : Continuous F) (ha : x ∈ a.e.source) :
    ∀ᶠ y in 𝓝 x, RegularAt a b F y := by
  filter_upwards [(a.e.continuousAt ha).eventually hf.2.eventually_analyticAt] with y hy
  exact ⟨hc.continuousAt,hy⟩

end Chart

structure Atlas (X : Type) [TopologicalSpace X] where
  chart : X → Chart X
  mem : ∀ x, x ∈ (chart x).e.source
  transition : ∀ (x y : X) {z}, z ∈ (chart x).e.source → z ∈ (chart y).e.source →
    Chart.RegularAt (chart x) (chart y) id z

end ANNS.ChapterIII.ComplexGeometry
