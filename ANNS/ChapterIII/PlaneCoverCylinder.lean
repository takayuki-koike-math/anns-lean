module

public import ANNS.ChapterIII.PlaneCoverDescent
public import ANNS.ChapterIII.RiemannSurfaces
public import ANNS.ChapterIII.PeriodicLogDescent
public import ANNS.ChapterIII.KazamaFunctions

/-! # ANNS III.2, p. 515. Rank one periods give the punctured complex plane. -/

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


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

open ANNS ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Elliptic

namespace PlaneCover

variable {q : ℂ → Y} {B : Atlas Y} {u v : ℂ}

open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_exp branch_analytic)

abbrev punctured := planeOpen Kazama.starPlane

def wind (u z : ℂ) : Kazama.starPlane := ⟨Complex.exp (z/u*τ),Complex.exp_ne_zero _⟩

theorem winding (u : ℂ) : line.Regular punctured (wind u) := by
  intro z
  apply Lift.lift
  · unfold wind
    fun_prop
  exact line_iff.mpr (line_good.mpr ((analyticAt_id.div_const.mul analyticAt_const).cexp))

theorem fiber (hu : u ≠ 0) :
    wind u z = wind u w ↔ w + -z ∈ AddSubgroup.zmultiples u := by
  rw [eq_comm,Subtype.ext_iff,AddSubgroup.mem_zmultiples_iff]
  change Complex.exp (w/u*τ) = Complex.exp (z/u*τ) ↔ _
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨i,hi⟩
    have h : w/u = z/u + (i:ℂ) := mul_right_cancel₀ τ_ne_zero
      (show w/u*τ = (z/u+(i:ℂ))*τ by rw [add_mul];exact hi)
    refine ⟨i,?_⟩
    rw [zsmul_eq_mul]
    field_simp at h
    linear_combination -h
  rintro ⟨i,hi⟩
  rw [zsmul_eq_mul] at hi
  refine ⟨i,?_⟩
  change w/u*τ = z/u*τ + i*τ
  rw [← add_mul]
  congr 1
  field_simp
  linear_combination -hi

theorem local_log (hu : u ≠ 0) (y : Kazama.starPlane) :
    ∃ s : Kazama.starPlane → ℂ,punctured.RegularAt line s y ∧ wind u ∘ s =ᶠ[𝓝 y] id := by
  let g : ℂ → ℂ := fun z => branch y.val z / τ * u
  have hg : AnalyticAt ℂ g y.val :=
    (branch_analytic y.property).div_const.mul analyticAt_const
  refine ⟨g ∘ Subtype.val, (line_iff.mpr (line_good.mpr hg)).comp
    (Lift.projection line Kazama.starPlane.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph y),?_⟩
  filter_upwards with t
  apply Subtype.ext
  change Complex.exp (branch y.val t.val / τ * u / u * τ) = t.val
  rw [mul_div_cancel_right₀ _ hu,div_mul_cancel₀ _ τ_ne_zero,branch_exp y.property t.property]

theorem rank_one [ConnectedSpace X] (hp : IsCoveringMap p)
    (ha : Lift.LocalBiholo A hp.isLocalHomeomorph line)
    (hu : u ≠ 0) (h : AddSubgroup.zmultiples u = (periodic_of_plane hp ha).periods) :
    ∃ E : A.Biholo punctured,∀ z,E.e (p z) = wind u z := by
  apply descend hp ha (winding u) (local_log hu)
  intro z w
  rw [(periodic_of_plane hp ha).fiber,fiber hu,h]

end PlaneCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
