module

public import ANNS.ChapterII.GeometricDescentContinuousMatrices
public import ANNS.ChapterII.RankDescentRefinedGauge

/-! # ANNS II.3.103. Compatibility with arbitrary refinements and changes of coordinates in I.7.26. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

variable {A L : Cocycle (space B) r} {ι κ : Type}

def changeOf (u : A.Change L ι) : CousinData.Change (cocycle A) (cocycle L) ι where
  W i := u.W i
  opened i := (u.W i).isOpen
  cover x := Opens.mem_iSup.mp (show x ∈ iSup u.W by rw [u.cover]; trivial)
  l := u.l
  r := u.rgt
  left := u.left
  right := u.right
  ψ i := evaluateOn B (u.ψ i)
  cont i := continuousOn_evaluateOn _

theorem changeOf_compatible (u : A.Change L ι) : (changeOf u).Compatible := by
  apply (changeOf u).compatible_iff.mpr
  intro i j x hi hj
  let T : Opens S := u.W i ⊓ u.W j
  let y : T := ⟨x,hi,hj⟩
  have he := congrArg (evaluate B y) (u.compatible i j
    (inf_le_left : T ≤ u.W i) inf_le_right)
  rw [map_mul,map_mul,evaluate_res,evaluate_res,evaluate_g,evaluate_g] at he
  change evaluateOn B (u.ψ i) x * _ = _ * evaluateOn B (u.ψ j) x
  rw [evaluateOn_mem _ (show x ∈ u.W i from hi),
    evaluateOn_mem _ (show x ∈ u.W j from hj)]
  exact he

theorem gauge_related (u : A.Gauge L) :
    CousinData.GaugeRelated (cocycle A) (cocycle L) :=
  CousinData.gauge_of_change (changeOf u.change) (changeOf_compatible _)

def domain {c : CousinData.Cocycle ι S (ComplexGL r)} {d : CousinData.Cocycle κ S (ComplexGL r)}
    (w : CousinData.Change c d S) (i : S) : Opens S := ⟨w.W i,w.opened i⟩

def fromChange (w : CousinData.Change (cocycle A) (cocycle L) S) (hw : w.Compatible)
    (hr : ∀ i, RegularGL B (domain w i) (w.ψ i)) : A.Change L S where
  W := domain w
  cover := top_unique (fun x _ ↦ Opens.mem_iSup.mpr (w.cover x))
  l := w.l
  rgt := w.r
  left := w.left
  right := w.right
  ψ i := sectionGL B _ (w.ψ i) (hr i)
  compatible i j T h k := by
    apply evaluate_ext
    intro x
    rw [map_mul,map_mul,evaluate_res,evaluate_res,sectionGL_value,sectionGL_value,evaluate_g,evaluate_g]
    exact w.compatible_iff.mp hw i j x.val (h x.property) (k x.property)

theorem gauge_iff {A L : Cocycle (space (Functions.continuous S)) r} :
    Nonempty (A.Gauge L) ↔ CousinData.GaugeRelated (cocycle A) (cocycle L) := by
  refine ⟨fun ⟨u⟩ ↦ gauge_related u,?_⟩
  rintro ⟨w,hw⟩
  exact ⟨(fromChange w hw (fun i ↦ regular_continuous _ (w.cont i))).direct⟩

end ANNS.ChapterII.Ringed.GeometricDescent
