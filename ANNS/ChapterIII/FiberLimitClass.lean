module

public import ANNS.ChapterIII.FiberUnionLinear
public import ANNS.ChapterI.CohomologyHausdorffRange

/-! # ANNS III.2.207. A limit of boundaries and the dimension of actual derived H¹. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.UnionOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.Bumping
open OrderedCech.Comparison.Along
open OrderedCech.Comparison.Trace
open OrderedCech.Comparison.FrechetCech
open Oka.Grauert Oka.Stein
variable {X : AnalyticSpace} {I J : Type} {U : I → Opens X} {V : J → Opens X}
variable {W Z : Opens X} (M : SheafOfModules.{0} X.R)
open ANNS.ChapterIII.SectionTopology Oka.Grauert.AnalyticSpace Oka.Grauert.Serre Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech Topology
open CategoryTheory.Abelian
variable [Cech.Models (X := X) M]

open Filter

abbrev cycles (U : I → Opens X) := Cech.Cycles (X := X) M U 1

def cycle (t : cochains (X := X) M U 1)
    (ht : d (sheaf (X := X) M) U 1 t = 0) : cycles (X := X) M U := ⟨t,ht⟩

abbrev projection (U : I → Opens X) := Cech.classMap (X := X) M U 1

def classMap (e : iSup U = W) :
    let _ := atOpenScalars (X := X) M W 1
    cycles (X := X) M U →ₗ[ℂ] atOpen (X := X) M W 1 :=
  let _ := atOpenScalars (X := X) M W 1
  (linear (X := X) M e).comp (projection (X := X) M U)

theorem classMap_apply (e : iSup U = W) (z : cycles (X := X) M U) :
    classMap (X := X) M e z = derived (X := X) M e z.val z.property := rfl

theorem classMap_onto (e : iSup U = W) (h : OnUnion (sheaf (X := X) M) U) :
    Surjective (classMap (X := X) M e) :=
  (linear_surjective (X := X) M e h).comp (Cech.boundaries (X := X) M U 1).range.mkQ_surjective

theorem projection_continuous (U : I → Opens X) :
    Continuous (projection (X := X) M U) :=
  (Cech.boundaries (X := X) M U 1).range.mkQL.continuous

theorem finite_t2 [Countable I] (e : iSup U = W) :
    let _ := atOpenScalars (X := X) M W 1
    FiniteDimensional ℂ (atOpen (X := X) M W 1) → T2Space (quotient (X := X) M U) := by
  let _ := atOpenScalars (X := X) M W 1
  intro _ h
  let : FiniteDimensional ℂ (quotient (X := X) M U) :=
    FiniteDimensional.of_injective _ (linear_injective (X := X) M e)
  exact ANNS.TopologicalCohomology.finite_cohomology_t2 _ _ (Cech.zero_composite (X := X) M U 1)

theorem infinite_of_limit [Countable I] (e : iSup U = W)
    {t : ℕ → cycles (X := X) M U} {z : cycles (X := X) M U}
    (h : Tendsto t atTop (𝓝 z)) (b : ∀ n, classMap (X := X) M e (t n) = 0)
    (k : classMap (X := X) M e z ≠ 0) :
    let _ := atOpenScalars (X := X) M W 1
    ¬ FiniteDimensional ℂ (atOpen (X := X) M W 1) := by
  let _ := atOpenScalars (X := X) M W 1
  intro _ fd
  let _ := finite_t2 (X := X) M e fd
  let π := projection (X := X) M U
  let L := linear (X := X) M e
  have l : Tendsto (π ∘ t) atTop (𝓝 (π z)) :=
    ((projection_continuous (X := X) M U).tendsto _).comp h
  have hπ : π ∘ t = fun _ => 0 := funext fun n => linear_injective (X := X) M e
    ((b n).trans (map_zero L).symm)
  rw [hπ] at l
  exact k ((congrArg L (tendsto_nhds_unique l tendsto_const_nhds)).trans (map_zero L))

end ANNS.ChapterIII.FiberExpansion.UnionOne

