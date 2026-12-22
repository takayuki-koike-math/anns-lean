module

public import ANNS.ChapterIII.DolbeaultSmoothAction
public import ANNS.ChapterIII.UnderlyingSmooth
public import ANNS.ChapterII.LocalDRDiagram

/-! # ANNS III.2.114. Smooth scalars in the real atlas act on every complex bundle display -/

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


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

variable (b : A.Pure n)

theorem global_smooth {f : X → ℂ} :
    letI := b.charted
    ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,ℂ) ∞ f → P.SmoothOn ⊤ f := by
  let := b.charted
  intro hf a z hz
  let x := a.val.e.symm z
  have hd := hf x
  rw [_root_.contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at hd
  have hh : ContDiffAt ℝ ∞ (f ∘ (b.coord x).symm) (b.coord x x) := hd.2
  have ht : AnalyticAt ℂ (b.coord x ∘ a.val.e.symm) z :=
    a.val.analytic hz (good_chart (b.admitted x) (b.mem x))
  have he : (f ∘ a.val.e.symm) =ᶠ[𝓝 z] (f ∘ (b.coord x).symm) ∘ (b.coord x ∘ a.val.e.symm) := by
    filter_upwards [(a.val.e.continuousAt_symm hz.1).eventually
      ((b.coord x).eventually_left_inverse (b.mem x))] with y hy
    exact congrArg f hy.symm
  exact ((hh.comp z (ht.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq he).contDiffWithinAt

theorem global_weight :
    letI := b.charted
    ∀ u : (LocalDeRham.smooth (H n) (TopCat.of X)).ring ⊤,P.SmoothOn ⊤ (glob u) := by
  let := b.charted
  intro u
  exact global_smooth P b (glob_smooth u)

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
