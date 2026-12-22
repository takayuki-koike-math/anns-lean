module

public import ANNSUedaBridge.GlobalContinuousExtraction

/-! # ANNS IV.3.2 and IV.3.7, degree zero. The kernel and closure of zero in degree zero -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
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



namespace FunctionsZero
open TwistSections
variable {n : ℕ}
local notation "S₀" => Line.baseSpace (B := B)

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic GlobalSections
open scoped Manifold ContDiff
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] (e : SurfaceMatch P.total)

variable (d : Dilation (center V)) (hd : ∀ t y,d.act t y = LinearModel.scale t y)

open scoped DirectSum ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
variable (sp : d.Split)

variable [CompactSpace X]

include u h p e hd sp

theorem separated :
    let _ := GlobalSections.natural (center V)
    T2Space (Along (center V)) := by
  let _ := GlobalSections.natural (center V)
  let _ : ∀ n, FiniteDimensional ℂ (Global P u p n) := finite P u p
  exact T2Space.of_injective_continuous
    ((components_bijective P u h p e d hd sp).1.comp (faithful P u h p e d hd sp))
    (all_continuous P u h p e d hd sp)

theorem kernel (x : Along (center V)) :
    let _ := GlobalSections.natural (center V)
    GlobalSections.series (center V) x = 0 ↔ x ∈ closure ({0} : Set (Along (center V))) := by
  let _ := GlobalSections.natural (center V)
  let _ : T2Space (Along (center V)) := separated P u h p e d hd sp
  dsimp only
  rw [closure_singleton,mem_singleton_iff]
  exact map_eq_zero_iff _ (faithful P u h p e d hd sp)

theorem series_continuous :
    let _ := GlobalSections.natural (center V)
    let _ := projective (center V)
    Continuous (GlobalSections.series (center V)) := by
  let _ := GlobalSections.natural (center V)
  let _ := projective (center V)
  exact (productIso P u p h e d hd sp).toHomeomorph.isInducing.continuous_iff.mpr
    (all_continuous P u h p e d hd sp)

theorem readJet_continuous (N : ℕ) :
    let _ := GlobalSections.natural (center V)
    Continuous (readJet P u p h e d hd sp N) := by
  let _ := GlobalSections.natural (center V)
  let _ : ∀ m,TopologicalSpace (Thick (center V) m) := jetSpace (center V)
  let _ := projective (center V)
  exact (partsTVS P u p h e d hd sp N).symm.continuous.comp
    ((projective_iff (center V) _).mp (series_continuous P u h p e d hd sp) N)

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
