module

public import ANNS.ChapterIII.FiberCompactLimit
public import ANNS.ChapterIII.FiberScalarRestriction

/-! # ANNS III.2.209. Scalar cycles as holomorphic double-overlap functions. -/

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

def entry (t : cycles L S U) (i j : I) : Y → ℂ :=
  extend L S (double L S t.val i j)

theorem entry_eq (t : cycles L S U) (hi : x ∈ U i) (hj : x ∈ U j) :
    entry L S t i j x = edgeFunction L S t.val i j ⟨x,hi,hj⟩ :=
  extend_eq L S (double L S t.val i j) ⟨x,hi,hj⟩

theorem entry_good (t : cycles L S U) (hi : x ∈ U i) (hj : x ∈ U j) :
    L.Good (entry L S t i j) x := good L S _ (show x ∈ U i ⊓ U j from ⟨hi,hj⟩)

theorem entry_triple (t : cycles L S U) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    entry L S t j k x - entry L S t i k x + entry L S t i j x = 0 := by
  rw [entry_eq L S t hj hk,entry_eq L S t hi hk,entry_eq L S t hi hj]
  exact triple L S t.property i j k x hi hj hk

theorem ext_cycle {t v : cycles L S U}
    (h : ∀ i j x, x ∈ U i → x ∈ U j → entry L S t i j x = entry L S v i j x) : t = v := by
  apply Subtype.ext
  apply ext_one L S
  intro i j y
  have e := h i j y y.property.1 y.property.2
  rw [entry_eq L S t y.property.1 y.property.2,entry_eq L S v y.property.1 y.property.2] at e
  exact e

theorem entry_zero (hi : x ∈ U i) (hj : x ∈ U j) :
    entry L S (0 : cycles L S U) i j x = 0 := by
  rw [entry_eq L S _ hi hj]
  rfl

theorem entry_add (t v : cycles L S U) (hi : x ∈ U i) (hj : x ∈ U j) :
    entry L S (t + v) i j x = entry L S t i j x + entry L S v i j x := by
  rw [entry_eq L S _ hi hj,entry_eq L S t hi hj,entry_eq L S v hi hj]
  rfl

theorem entry_smul (c : ℂ) (t : cycles L S U) (hi : x ∈ U i) (hj : x ∈ U j) :
    entry L S (c • t) i j x = c * entry L S t i j x := by
  rw [entry_eq L S _ hi hj,entry_eq L S t hi hj]
  let W := meet (X := TopCat.of Y) U ![i,j]
  let y : W := ⟨x,by intro k;fin_cases k;exact hi;exact hj⟩
  let e := fun z : O L S W => value L S z y
  let u : O L S W := t.val ![i,j]
  let t₀ := fun z : Oka.Transfer.Coeff (smooth L S).R ⊤ =>
    (show L.Ring W from Oka.Transfer.ρ (smooth L S).R (show W ≤ ⊤ from le_top) z).val y
  change t₀ ((smooth L S).scalars c) * e u = c * e u
  rw [smooth_scalars]
  rfl

end ANNS.ChapterIII.FiberExpansion.Scalar


