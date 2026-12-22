module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import ANNS.ChapterIII.PrimitiveTranslations

/-! # ANNS III.2.178. Each primitive is a local biholomorphism -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation

variable {A : Atlas X} {b : A.Pure 1} (e : (Tangent.canonical b).data.Frame ⊤)

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open ANNS.ChapterIII.Hypersurface (plane)
open Function
variable {i j x : X} {f : X → ℂ} {z : ℂ}


open Metric

namespace Primitive

variable {e} (u v : Primitive e)

theorem inverse_analytic (hi : x ∈ (chart b i).source) (hu : x ∈ u.c.source) :
    AnalyticAt ℂ (chart b i ∘ u.c.symm) (u.c x) := by
  let c := chart b i
  have he := u.in_coord hi hu
  have hd : deriv (u.c ∘ c.symm) (c x) ≠ 0 :=
    (u.reads x hu i hi).deriv.symm ▸ coeff_ne e i hi.1
  have hf : (u.c ∘ c.symm) (c x) = u.c x := congrArg u.c (c.left_inv hi)
  rw [← hf,← analyticAt_comp_iff_of_deriv_ne_zero he hd]
  apply analyticAt_id.congr
  filter_upwards [(c.tendsto_symm hi).eventually (u.c.eventually_left_inverse hu),
      c.eventually_right_inverse (c.map_source hi)] with y hy hy'
  exact (hy'.symm.trans (congrArg c hy.symm))

theorem inverse_regular (hz : z ∈ u.c.target) :
    line.RegularAt A u.c.symm z := by
  let i := u.c.symm z
  apply (regularAt_iff (b.admitted i) (b.mem i)).mpr
  refine ⟨u.c.symm.continuousAt hz,fun j => ?_⟩
  have h := u.inverse_analytic (center b i) (u.c.map_target hz)
  rw [u.c.right_inv hz] at h
  rw [Subsingleton.elim j 0]
  exact line_good.mpr h

end Primitive

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
