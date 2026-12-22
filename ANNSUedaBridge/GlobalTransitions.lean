module

public import ANNSUedaBridge.GlobalTruncation

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Truncating homogeneous coordinates and reading analytic functions -/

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

def readJet (h : P.IsUnitaryFlat) (e : SurfaceMatch P.total) (d : Dilation (center V))
    (hd : ∀ t y,d.act t y = LinearModel.scale t y) (sp : d.Split) (N : ℕ) :
    Along (center V) →ₗ[ℂ] Partial P u p N :=
  (parts P u p h e d hd sp N).symm.toLinearMap.comp (restrictJet (center V) N)

theorem readJet_weight (N : ℕ) (x : Along (center V)) (k : Fin (N+1)) :
    includeTerm P u p h e k.val (readJet P u p h e d hd sp N x k) = homogeneous d k.val x :=
  ((parts_eq P u h p e d hd sp N _ x).mp
    ((parts P u p h e d hd sp N).apply_symm_apply _)) k

theorem readJet_trace (N i : ℕ) (f : Line.Sections P (stageDisc i)) (k : Fin (N+1)) :
    readJet P u p h e d hd sp N (trace P e i f) k = sectionTerm P u p h i k.val f := by
  apply include_injective P u h p e k.val
  rw [readJet_weight,extract P u h p e d hd]

theorem readJet_polynomial (N : ℕ) (x : ⨁ k, Global P u p k) (k : Fin (N+1)) :
    readJet P u p h e d hd sp N (polynomial P u p h e x) k = x k.val := by
  apply include_injective P u h p e k.val
  rw [readJet_weight,polynomial_weight P u h p e d hd]

theorem readJet_assemble (N : ℕ) (x : Partial P u p N) :
    readJet P u p h e d hd sp N (assemble P u p h e N x) = x :=
  (parts P u p h e d hd sp N).symm_apply_apply _

theorem discard {M N : ℕ} (l : M ≤ N) (x : Thick (center V) N) (i : Fin (M+1)) :
    (parts P u p h e d hd sp M).symm (Line.GlobalJet.down (center V) l x) i =
    (parts P u p h e d hd sp N).symm x (Fin.castLE (Nat.succ_le_succ l) i) := by
  obtain ⟨y,rfl⟩ := restrict_surjective sp N x
  rw [down_restrictJet]
  apply include_injective P u h p e i.val
  exact (readJet_weight P u h p e d hd sp M y i).trans
    (readJet_weight P u h p e d hd sp N y (Fin.castLE (Nat.succ_le_succ l) i)).symm

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
