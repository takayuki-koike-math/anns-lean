module

public import ANNSUedaBridge.RadialWeight

/-! # ANNS IV.3.4. Comparison of the monomial classes in both models -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

namespace Monomial
open Overlap

open scoped Manifold ContDiff
variable [Finite P.I]
open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open AnalyticGerm
open scoped Panels Functions
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)]
  (e : SurfaceMatch P.total)

variable (d : Dilation (center V)) (hd : ∀ t y,d.act t y = LinearModel.scale t y)

open scoped ANNS.ChapterIV.SmoothCurve.Logarithmic
variable [CompactSpace X] (hr : ReducedAnalyticCurve (center V))
include hd

theorem mode_piece (i n : ℕ) (c : Overlap.Cocycle B (adjust a u) (stageDisc i) F) :
    let _ := Families.natural (center V)
    let f := germIso P h l e hr
    d.mode n (f (germ P i (firstClass P u h (radial i) p c))) =
      f (germ P i (firstClass P u h (radial i) p (hol P u c (radial i) n))) := by
  let _ := Families.natural (center V)
  dsimp only
  rw [as_class P u h p l e hr i c,as_class P u h p l e hr i (hol P u c (radial i) n),
    d.mode_cycle]
  apply Cycle.class_refine _ _ ⟨id,fun _ => le_rfl⟩
  intro j k y hj hk
  apply Subtype.ext
  let g := edge P u h p e i c j k
  let m := edge P u h p e i (hol P u c (radial i) n) j k
  have he := d.coefficient_apply (p:=y) (f:=g) (a:=
    ((panels P i).analytic (compare P e i (toCycle P u h (radial i) p c))).val
      j k y hj hk) n rfl
  refine he.trans (show (↑(d.weight n g) : Filter.Germ (𝓝ˢ ({y.val} : Set (Total V))) ℂ) =
      ↑m from ?_)
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [((panels P i).patch j).isOpen.mem_nhds hj,
    ((panels P i).patch k).isOpen.mem_nhds hk] with z hz hw
  exact edge_weight P u h p e d hd i n c j k hz hw

theorem mode_iff (i n : ℕ) (x : HOne P (stageDisc i)) :
    let _ := Families.natural (center V)
    d.mode n (germIso P h l e hr (germ P i x)) = 0 ↔
      Line.coeff P u h (radial i) p l x n = 0 := by
  let _ := Families.natural (center V)
  dsimp only
  obtain ⟨F,c,rfl⟩ := formula P u h (radial i) p l x
  rw [mode_piece P u h p l e d hd hr i n c,map_eq_zero_iff _ (germIso P h l e hr).injective]
  exact germ_iff P u h p l i n c

end Monomial
end LinearTube
end
end ANNS.ChapterIV.JetTopology
