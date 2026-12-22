module

public import ANNS.ChapterIII.FiberCompactSections

/-! # ANNS III.2.207–209. The product compact-open topology on the actual ordered cochains. -/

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

abbrev cochainTopology (U : I → Opens Y) (n : ℕ) : TopologicalSpace (cochains L S U n) :=
  @Pi.topologicalSpace (Fin (n+1) → I) (fun t => O L S (meet (X := TopCat.of Y) U t))
    (fun t => topology L S (meet (X := TopCat.of Y) U t))

abbrev cycles (U : I → Opens Y) := UnionOne.cycles (X := smooth L S) (unitSheaf L) U
abbrev cycleTopology (U : I → Opens Y) : TopologicalSpace (cycles L S U) :=
  Cech.cycleTopology (X := smooth L S) (unitSheaf L) U 1

def cycle (v : cochains L S U 1) (hv : differential L S U 1 v = 0) : cycles L S U := ⟨v,hv⟩

def edgeFunction (v : cochains L S U 1) (i j : I) : C(↥(U i ⊓ U j),ℂ) :=
  functions L S _ (double L S v i j)

theorem componentwise {n : ℕ} {t : ℕ → cochains L S U n} {v : cochains L S U n} :
    let _ := cochainTopology L S U n
    Tendsto t atTop (𝓝 v) ↔ ∀ i : Fin (n+1) → I,
      Tendsto (fun m => functions L S (Cech.patch (X := smooth L S) U i) (t m i))
        atTop (𝓝 (functions L S _ (v i))) := by
  let _ := cochainTopology L S U n
  refine (@tendsto_pi_nhds ℕ (Fin (n+1) → I) (fun i => O L S (meet (X := TopCat.of Y) U i))
    (fun i => topology L S (meet (X := TopCat.of Y) U i)) t v atTop).trans ?_
  refine forall_congr' fun i => ?_
  let W := Cech.patch (X := smooth L S) U i
  let _ := topology L S W
  exact (function_embedding L S W).tendsto_nhds_iff

theorem edge_limit {t : ℕ → cochains L S U 1} {v : cochains L S U 1}
    (h : ∀ i j, Tendsto (fun n => edgeFunction L S (t n) i j) atTop
      (𝓝 (edgeFunction L S v i j))) :
    let _ := cochainTopology L S U 1
    Tendsto t atTop (𝓝 v) := by
  let _ := cochainTopology L S U 1
  apply (componentwise L S).mpr
  intro z
  obtain ⟨i,j,rfl⟩ : ∃ i j, z = ![i,j] := ⟨z 0,z 1,by funext k;fin_cases k <;> rfl⟩
  let W := Cech.patch (X := smooth L S) U ![i,j]
  let r : W ≤ U i ⊓ U j := fun _ hx => ⟨hx 0,hx 1⟩
  let e : C(W,↥(U i ⊓ U j)) := ⟨Set.inclusion r,continuous_inclusion _⟩
  exact ((ContinuousMap.continuous_precomp e).tendsto _).comp (h i j)

theorem cycle_limit {t : ℕ → cycles L S U} {v : cycles L S U}
    (h : ∀ i j, Tendsto (fun n => edgeFunction L S (t n).val i j) atTop
      (𝓝 (edgeFunction L S v.val i j))) :
    let _ := cycleTopology L S U
    Tendsto t atTop (𝓝 v) := by
  let _ := cochainTopology L S U 1
  let _ := cycleTopology L S U
  exact (@tendsto_subtype_rng _ (cochainTopology L S U 1) ℕ
    (fun z => differential L S U 1 z = 0)
    atTop t v).mpr (edge_limit L S h)

end ANNS.ChapterIII.FiberExpansion.Scalar


