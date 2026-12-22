module

public import ANNS.ChapterIII.BumpSteinSlice
public import ANNS.ChapterIII.PshReducedSame
public import ANNS.ChapterIII.PshAtlasJoint

/-! # ANNS III.2.158. Compatible coordinates on a manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}

/-- A manifold coordinate compatible with the original analytic functions.
    It may be used at *any* point of its source. -/
structure Coordinate (A : Functions X) where
  dim : ℕ
  e : OpenPartialHomeomorph X (H dim)
  pres : Presentation (onOpen A ⟨e.source,e.open_source⟩)
    (fun y : ↥(⟨e.source,e.open_source⟩ : Opens X) => e y.val)

def Coordinates (A : Functions X) : Prop :=
  ∀ x : X, ∃ a : Coordinate A, x ∈ a.e.source

theorem coordinates {R : ANNS.ChapterII.Ringed.LocRingSpC} (m : IsComplexManifold R) :
    Coordinates (AnalyticGeometry.Potentials.base (example_2_31_i m)) := by
  intro x
  let B := m.chart.atlas
  let a := B.chart x
  let p := (B.admits_chart x).patch (B.mem x)
  let b := (AnalyticGeometry.Potentials.same_manifold m).symm.patch p
  exact ⟨⟨a.dim,a.e,b.pres⟩,B.mem x⟩

namespace Coordinate
variable (a : Coordinate A)

abbrev source : Opens X := ⟨a.e.source,a.e.open_source⟩

def patch (h : p ∈ a.e.source) : Space.Patch A p :=
  ⟨a.source,h,a.dim,a.e,a.pres⟩

theorem germ {D : Type} {P : Condition D} {u : X → D} {h : p ∈ a.e.source}
    (l : InPatch (a.patch h) P u) :
    ∃ S : Set (H a.dim), IsOpen S ∧ a.e p ∈ S ∧
      ∃ w : H a.dim → D, P a.dim S w ∧ u ∘ a.e.symm =ᶠ[𝓝 (a.e p)] w := by
  obtain ⟨S,w,o,s,i,e⟩ := l
  refine ⟨S,o,s,w,i,?_⟩
  filter_upwards [(a.e.tendsto_symm h).eventually e,
    a.e.open_target.mem_nhds (a.e.map_source h)] with z hz hz'
  exact hz.trans (congrArg w (a.e.right_inv hz'))

theorem smooth_coord {l : ℕ∞ω} (h : p ∈ a.e.source) (s : CkAt A l v p) :
    ContDiffAt ℝ l (v ∘ a.e.symm) (a.e p) := by
  obtain ⟨S,o,x,w,d,e⟩ := a.germ ((in_any (stable_smooth l) (a.patch h)).mp s)
  exact (d.contDiffAt (o.mem_nhds x)).congr_of_eventuallyEq e

theorem strict_coord (h : p ∈ a.e.source) (s : CkStrictAt A 2 v p) :
    ContDiffAt ℝ 2 (v ∘ a.e.symm) (a.e p) ∧
      StrictAt (Plane.ofReal (v ∘ a.e.symm)) (a.e p) := by
  obtain ⟨S,o,x,w,⟨d,t⟩,e⟩ := a.germ ((strict_joint_any (a.patch h)).mp s)
  refine ⟨(d.contDiffAt (o.mem_nhds x)).congr_of_eventuallyEq e,(t _ x).congr ?_⟩
  exact e.symm.mono fun _ hz => congrArg (fun r : ℝ => (r : WithBot ℝ)) hz

end Coordinate

end ANNS.ChapterIII.Bumping.Support
