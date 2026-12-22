module

public import ANNS.ChapterIII.KazamaCurveSplitting

/-! # ANNS III.2.198. Pullback along the projection on sections and on the two annular patches -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.BaseCurve

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) {x y : ℂ × ℂ}
variable {C D : Set ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
variable (S : Slice a) {g : ℂ → ℂ}
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
open ANNS.ChapterIII.Coherence
variable {P Q : Opens (Curve A)}
attribute [local instance] sheafModule
attribute [local instance] curveScalar
variable (hu : ‖u‖ = 1) {W L : Opens (Total A hu)}

def pull (h : MapsTo (projection A hu) W P) (s : B A P) : O A hu W :=
  let f := projectionMorphism A hu
  let T := ANNS.ChapterII.Ringed.Functions.pre (ANNS.ChapterII.Ringed.Functions.base f) P
  let t : O A hu T := f.val.c.app (op P) (readRing A s)
  rst (ringModule A hu) (show W ≤ T from fun _ hx => h hx) t

theorem pull_val (h : MapsTo (projection A hu) W P) (s : B A P) (x : W) :
    pointValue A hu (pull A hu h s) x = valAt A s ⟨projection A hu x.val,h x.property⟩ :=
  Atlas.pullback (projectionMorphism A hu) P (readRing A s) ⟨x.val,h x.property⟩

theorem pull_coord (h : MapsTo (projection A hu) W P) (s : B A P)
    (hx : x ∈ upstairs) (kx : π A hu x ∈ W) (j : q A x.1 ∈ P) :
    pointValue A hu (pull A hu h s) ⟨π A hu x,kx⟩ = valAt A s ⟨q A x.1,j⟩ :=
  (pull_val A hu h s _).trans (congrArg (valAt A s) (Subtype.ext (projection_apply A hu hx)))

def pullLinear (h : MapsTo (projection A hu) W P) : B A P →ₗ[ℂ] O A hu W where
  toFun := pull A hu h
  map_add' s t := by
    apply extO
    intro x
    rw [pointValue_add,pull_val,pull_val,pull_val,valAt_add]
  map_smul' z s := by
    apply extO
    intro x
    rw [RingHom.id_apply,pointValue_smul,pull_val,pull_val,valAt_smul]

def pullPair (U : Opens ℂ) : pairB A →ₗ[ℂ] chartPair A hu U :=
  (pullLinear A hu (projection_left A hu U)).prodMap
    (pullLinear A hu (projection_right A hu U))

def pullOverlap (U : Opens ℂ) : B A (bothOpen A) →ₗ[ℂ] O A hu (intersection A hu U) :=
  pullLinear A hu (projection_both A hu U)

theorem pull_bd (U : Opens ℂ) (s : pairB A) :
    pullOverlap A hu U (bd A s) = boundary A hu U (pullPair A hu U s) := by
  apply extO
  intro x
  change pointValue A hu (pull A hu (projection_both A hu U) (bd A s)) x = _
  rw [pull_val,bd_val,boundary_value]
  exact congrArg₂ (· - ·) (pull_val A hu (projection_right A hu U) s.2
    ⟨x.val,x.property.2⟩).symm (pull_val A hu (projection_left A hu U) s.1
    ⟨x.val,x.property.1⟩).symm

theorem pull_kills (U : Opens ℂ) (s : B A (bothOpen A)) (e : connect A s = 0) :
    connecting A hu U (pullOverlap A hu U s) = 0 := by
  have k : s ∈ LinearMap.range (bd A) := (connect_kernel A).symm ▸
    (show s ∈ LinearMap.ker (connect A) from e)
  obtain ⟨t,rfl⟩ := k
  rw [pull_bd,← LinearMap.mem_ker,← connecting_kernel]
  exact ⟨_,rfl⟩

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
