module

public import ANNS.ChapterIII.TotalComplexDifferential
public import ANNS.ChapterIII.TotalDisplayExtension
public import ANNS.ChapterIII.DolbeaultFineResolutions

/-! # ANNS III.2.126. The fine resolution of the sheaf of flat sections by total forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
open Dolbeault
set_option maxHeartbeats 1300000


theorem primitives (b : A.Pure n) :
    letI := b.charted
    (diagram u b).Primitives := by
  let := b.charted
  intro k U x hx s H
  change Pieces P U (k+1) at s
  change differential u.metric U (k+1) s = 0 at H
  obtain ⟨a,ha,hs,hm,hc⟩ := ball_frame u hx
  let y := (presheaf P (k+1)).restriction a.base U hs s
  have hcl : u.metric.connection.D a.base
      (assemble P a.base (k+1) y) = 0 := by
    change u.metric.connection.D a.base
      (assemble P a.base (k+1) ((presheaf P (k+1)).restriction a.base U hs s)) = 0
    rw [assemble_restrict,← u.metric.connection.restrict_D,← assemble_d,H,map_zero,map_zero]
  obtain ⟨v,hv⟩ := on_ball u.metric a hm hc ha (assemble_mem (y : Pieces P a.base (k+1))) hcl
  refine ⟨a.base,ha,hs,v,?_⟩
  exact assemble_injective ((assemble_d u.metric v).trans hv)

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)

open ANNS.ChapterII.FunctionRegularity

theorem resolution :
    letI := b.charted
    letI := b.real ∞
    LocalResolution (Coeff (TopCat.of X)) (localToSmooth 𝓘(ℝ,H n) (TopCat.of X) ⊤)
      (diagram u b).K (diagram u b).ι := by
  let := b.charted
  let := b.real ∞
  exact (diagram u b).resolution (primitives u b)

abbrev flatSheaf : SheafOfModules.{0} (Coeff (TopCat.of X)) :=
  letI := b.charted
  letI := b.real ∞
  (diagram u b).H0

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
