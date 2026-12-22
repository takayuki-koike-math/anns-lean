module

public import ANNS.ChapterIII.FiberCompactLimit
public import ANNS.ChapterIII.FiberNaturalIso

/-! # ANNS III.2.207–209. Intrinsic non-separated topology and the closure of zero for scalar classes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Scalar

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
open Set Function Filter Topology ComplexGeometry ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology Topology
variable {Y : Type} [TopologicalSpace Y] (L : ComplexGeometry.Atlas Y)
variable (S : IsComplexSpace L.object)
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {I J : Type} {U : I → Opens Y} {V : J → Opens Y}
variable {W Z : Opens Y} {x : Y} {i j k : I}
open Oka.Grauert.AnalyticSpace
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] models

attribute [local instance] scalars

abbrev oneTopology (W : Opens Y) : TopologicalSpace (cohomology L W 1) :=
  UnionOne.topology (X := smooth L S) (unitSheaf L) W

theorem one_tvs (W : Opens Y) :
    let _ := oneTopology L S W
    IsTopologicalAddGroup (cohomology L W 1) ∧ ContinuousSMul ℂ (cohomology L W 1) := by
  rw [← compatible L S W 1]
  exact UnionOne.natural_tvs (X := smooth L S) (unitSheaf L) W

theorem restriction_continuous (d : Z ≤ W) :
    let _ := oneTopology L S W
    let _ := oneTopology L S Z
    Continuous (Bump.restriction S (unitSheaf L) d 1) :=
  UnionOne.restriction_continuous (X := smooth L S) (unitSheaf L) d

variable [Countable I] (e : iSup U = W)

theorem classMap_continuous :
    let _ := cycleTopology L S U
    let _ := oneTopology L S W
    Continuous (classMap L S e) :=
  UnionOne.classMap_continuous (X := smooth L S) (unitSheaf L) e

theorem classMap_quotient (l : Along.OnUnion (ab L S) U) :
    let _ := cycleTopology L S U
    let _ := oneTopology L S W
    IsQuotientMap (classMap L S e) :=
  UnionOne.leray_quotient (X := smooth L S) (unitSheaf L) e l

variable {t : ℕ → cycles L S U} {z : cycles L S U}
variable (h : let _ := cycleTopology L S U; Tendsto t atTop (𝓝 z))
    (b : ∀ n, classMap L S e (t n) = 0)
include h b

theorem in_closure :
    let _ := oneTopology L S W
    classMap L S e z ∈ closure ({0} : Set (cohomology L W 1)) := by
  let _ := cycleTopology L S U
  let _ := oneTopology L S W
  exact mem_closure_of_tendsto (((classMap_continuous L S e).tendsto _).comp h)
    (Eventually.of_forall fun n => b n)

theorem nonclosed (k : classMap L S e z ≠ 0) :
    let _ := oneTopology L S W
    ¬ T2Space (cohomology L W 1) ∧ ¬ FiniteDimensional ℂ (cohomology L W 1) := by
  let _ := oneTopology L S W
  refine ⟨?_,infinite_of_limit L S e h b k⟩
  intro h₂
  have v : classMap L S e z ∈ closure ({0} : Set (cohomology L W 1)) := in_closure L S e h b
  rw [isClosed_singleton.closure_eq] at v
  exact k v

end ANNS.ChapterIII.FiberExpansion.Scalar

