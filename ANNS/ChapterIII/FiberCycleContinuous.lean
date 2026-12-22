module

public import ANNS.ChapterIII.FiberScalarEdges

/-! # ANNS III.2.209. Continuity of maps into the cycle space can be checked on compact-open edge functions. -/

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

variable {E : Type} [TopologicalSpace E]

theorem cochain_continuous {n : ℕ} {t : E → cochains L S U n}
    (h : ∀ i : Fin (n+1) → I,
      Continuous (fun m => functions L S (Cech.patch (X := smooth L S) U i) (t m i))) :
    let _ := cochainTopology L S U n
    Continuous t := by
  let _ := cochainTopology L S U n
  apply continuous_iff_continuousAt.mpr
  intro x
  refine (@tendsto_pi_nhds E (Fin (n+1) → I) (fun i => O L S (meet (X := TopCat.of Y) U i))
    (fun i => topology L S (meet (X := TopCat.of Y) U i)) t (t x) (𝓝 x)).mpr ?_
  intro i
  let W := Cech.patch (X := smooth L S) U i
  let _ := topology L S W
  exact (function_embedding L S W).tendsto_nhds_iff.mpr ((h i).tendsto x)

theorem cycle_continuous (t : E → cycles L S U)
    (h : ∀ i j, Continuous (fun m => edgeFunction L S (t m).val i j)) :
    let _ := cycleTopology L S U
    Continuous t := by
  let _ := cochainTopology L S U 1
  let _ := cycleTopology L S U
  suffices c : Continuous (fun z => (show cochains L S U 1 from (t z).val)) from
    c.subtype_mk (fun z => (t z).property)
  apply cochain_continuous L S (U := U) (n := 1)
  intro z
  obtain ⟨i,j,rfl⟩ : ∃ i j, z = ![i,j] := ⟨z 0,z 1,by funext k;fin_cases k <;> rfl⟩
  let W := Cech.patch (X := smooth L S) U ![i,j]
  let r : W ≤ U i ⊓ U j := fun _ hx => ⟨hx 0,hx 1⟩
  let e : C(W,↥(U i ⊓ U j)) := ⟨Set.inclusion r,continuous_inclusion _⟩
  exact (ContinuousMap.continuous_precomp e).comp (h i j)

end ANNS.ChapterIII.FiberExpansion.Scalar

