module

public import ANNS.ChapterIII.PshExhaustion
public import ANNS.ChapterIII.LeviComposition

/-! # ANNS III.2.113. Chart compatibility of the complex Hessian of an exhaustion potential -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

open Manifold Bundle Bornology
open scoped Bundle InnerProductSpace

namespace Metric

variable (a : Metric h)
local notation "T" => 𝓘(ℝ,H n)

open Plurisubharmonic Plurisubharmonic.Chain Plurisubharmonic.Strict
open Levi Hypersurface
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

variable {φ : X → ℝ}

def globalLevi (h : A.Pure n) (f : X → ℝ) (x : X) : Mat n :=
  matrix (f ∘ (h.coord x).symm) (h.coord x x)

theorem globalLevi_chart (hh : A.RealCOn ∞ φ univ) (hc : A.Admits ⟨n,c⟩)
    (hz : z ∈ c.target) :
    h.matrixIn (globalLevi h φ) c z = matrix (φ ∘ c.symm) z := by
  let d := h.coord (c.symm z)
  have hd : A.Admits ⟨n,d⟩ := h.admitted _
  have ht : z ∈ (between c d).source := ⟨hz,h.mem _⟩
  have hg : ContDiffAt ℝ 2 (φ ∘ d.symm) (between c d z) :=
    ((realC_iff hd (h.mem _)).mp (hh _ trivial)).of_le (by simp)
  let F := between c d
  have hv : AnalyticAt ℂ F z := (transition hc hd).forward z ht
  have he : lift (φ ∘ c.symm) =ᶠ[𝓝 z] lift (φ ∘ d.symm) ∘ F := by
    filter_upwards [F.open_source.eventually_mem ht] with y hy
    exact congrArg (fun t ↦ (φ t:ℂ)) (d.left_inv hy.2).symm
  change pullMetric (matrix (φ ∘ d.symm)) F z = _
  apply Matrix.ext
  intro i j
  rw [pullMetric_apply,← levi_matrix (smooth_lift hg),← levi_comp (smooth_lift hg) hv,
    ← levi_congr he]
  rfl

theorem globalLevi_near (hh : A.RealCOn ∞ φ univ) (hc : A.Admits ⟨n,c⟩)
    (hz : z ∈ c.target) :
    h.matrixIn (globalLevi h φ) c =ᶠ[𝓝 z] matrix (φ ∘ c.symm) :=
  (c.open_target.eventually_mem hz).mono (fun _ hy ↦ globalLevi_chart hh hc hy)

theorem shifted_realC (hφ : PshExhaustion A φ) (s : ℝ) :
    A.RealCOn ∞ (shifted s ∘ φ) univ :=
  fun y _ ↦ (shifted_smooth s).contDiffAt.comp _ (show
    ContDiffAt ℝ ∞ (φ ∘ (A.chart y).e.symm) ((A.chart y).e y) from hφ.smooth y trivial)

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
