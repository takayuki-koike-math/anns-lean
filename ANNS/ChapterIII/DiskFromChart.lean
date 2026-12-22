module

public import ANNS.ChapterIII.HolomorphicDisks
public import ANNS.ChapterIII.AtlasLinearMaps

/-! # ANNS III.2.88. Any analytic disk contained in a coordinate image gives an actual morphism of the corresponding locally ringed spaces. -/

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
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open Plurisubharmonic.Strict AnalyticGeometry.Potentials

variable {l : ℕ∞ω}

open Tangent

variable {γ : ℂ → H a.dim}

def fromDisk (a : Chart X) (γ : ℂ → H a.dim) (z : disk) : X :=
  a.e.symm (γ z)

theorem disk_regular (ha : A.Admits a)
    (hγ : AnalyticOnNhd ℂ γ (ball 0 1)) (hi : MapsTo γ (ball 0 1) a.e.target) :
    diskAtlas.Regular A (fromDisk a γ) := by
  intro z
  have hz : z.val ∈ ball (0 : ℂ) 1 := disk_ball ▸ z.property
  have hs : fromDisk a γ z ∈ a.e.source := a.e.map_target (hi hz)
  apply (regularAt_iff ha hs).mpr
  have hg : diskAtlas.Good (γ ∘ Subtype.val) z :=
    (line_iff.mp (disk_val z)).postcomp (hγ _ hz)
  refine ⟨(a.e.continuousAt_symm (hi hz)).comp (f := γ ∘ Subtype.val) hg.continuousAt,fun i ↦ ?_⟩
  apply (good_pi.mp hg i).congr
  exact Eventually.of_forall fun t ↦ congrFun (a.e.right_inv
    (hi (show t.val ∈ ball (0 : ℂ) 1 by rw [← disk_ball]; exact t.property))).symm i

def disk_morphism (ha : A.Admits a)
    (hγ : AnalyticOnNhd ℂ γ (ball 0 1)) (hi : MapsTo γ (ball 0 1) a.e.target) :
    Disk A.object :=
  morphism (disk_regular ha hγ hi)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
