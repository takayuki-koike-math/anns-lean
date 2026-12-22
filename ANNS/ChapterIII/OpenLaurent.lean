module

public import ANNS.ChapterIII.OpenCurveMeromorphic

/-! # ANNS III.2, pp. 515 and 517–518. Negative Laurent polynomials with arbitrary pole orders and no fixed global bound. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace OpenCurve

open Function OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison Descent
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

open Picard ANNS.ChapterIII.FiberExpansion.CechOne
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {ι : Type}
  {V : ι → Opens X} {P : ι → X → ℂ} {x : X}

open TranslationCurve (chart center good_chart_iff chart_good)

/-- Coefficient j is the coefficient at degree −(j+1). -/
def principalPart (c : ℂ) (a : Fin n → ℂ) (z : ℂ) :=
  ∑ i, a i / (z-c)^(i.val+1)

theorem meromorphic_part (c : ℂ) (a : Fin n → ℂ) : Meromorphic (principalPart c a) := by
  intro z
  exact MeromorphicAt.fun_sum (G:=fun i : Fin n => fun w : ℂ => a i / (w-c)^(i.val+1))
    fun i _ => analyticAt_const.meromorphicAt.fun_div
      (((analyticAt_id.sub analyticAt_const).pow (i.val+1)).meromorphicAt)

def localPart (b : M.Pure 1) (x : X) (a : Fin n → ℂ) : X → ℂ :=
  principalPart (chart b x x) a ∘ chart b x

theorem local_meromorphic (b : M.Pure 1) (x : X) (a : Fin n → ℂ) :
    meromorphicAt b (localPart b x a) x := by
  let e := chart b x
  apply (meromorphic_part (e x) a (e x)).congr
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
  filter_upwards [e.eventually_right_inverse (e.map_source (center b x))] with z hz
  exact congrArg (principalPart (e x) a) hz.symm

theorem local_expansion (b : M.Pure 1) (x : X) (a : Fin n → ℂ) {f : X → ℂ}
    (hf : M.Good (f - localPart b x a) x) :
    AnalyticAt ℂ ((f ∘ (chart b x).symm) - principalPart (chart b x x) a) (chart b x x) := by
  let e := chart b x
  apply ((good_chart_iff (center b x)).mp hf).congr
  filter_upwards [e.eventually_right_inverse (e.map_source (center b x))] with z hz
  exact congrArg (f (e.symm z) - ·) (congrArg (principalPart (e x) a) hz)

end OpenCurve

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
