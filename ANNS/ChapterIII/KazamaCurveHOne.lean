module

public import ANNS.ChapterIII.KazamaPullClass

/-! # ANNS III.2.198. The basis of the cohomology of the base and pullback in that basis -/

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

theorem curveClass_injective : Injective (curveClass A) := by
  let _ := oneTopology A unit_norm circular_star
  let f := fun x : curveH A 1 => reduce (circular_star unit_norm)
    (sheafOne A unit_norm circular_star (onClasses A unit_norm starPlane x))
  exact (show LeftInverse f (curveClass A) from onClasses_reduce A unit_norm).injective

def curveBasis : ℂ ≃ₗ[ℂ] curveH A 1 :=
  LinearEquiv.ofBijective (curveClass A) ⟨curveClass_injective A,curveClass_onto A⟩

theorem curveBasis_apply (b : ℂ) : curveBasis A b = connect A (seamB A b) := rfl

theorem curve_dimension : Module.finrank ℂ (curveH A 1) = 1 :=
  (curveBasis A).symm.finrank_eq.trans (Module.finrank_self ℂ)

abbrev curveTopology : TopologicalSpace (curveH A 1) := via (curveBasis A)

def basisTop : let _ := curveTopology A; ℂ ≃L[ℂ] curveH A 1 :=
  let _ := curveTopology A
  viaIso (curveBasis A)

theorem in_basis (x : curveH A 1) :
    let _ := oneTopology A hu circular_star
    sheafOne A hu circular_star (onClasses A hu starPlane x) =
      Kazama.insert (circular_star hu) ((curveBasis A).symm x) := by
  let _ := oneTopology A hu circular_star
  obtain ⟨b,rfl⟩ := (curveBasis A).surjective x
  rw [LinearEquiv.symm_apply_apply]
  exact onClasses_insert A hu b

theorem read_basis (x : curveH A 1) :
    let _ := oneTopology A hu circular_star
    (curveBasis A).symm x = reduce (circular_star hu)
      (sheafOne A hu circular_star (onClasses A hu starPlane x)) := by
  let _ := oneTopology A hu circular_star
  rw [in_basis,reduce_insert]

def onClassesTop :
    let _ := curveTopology A
    let _ := oneTopology A hu circular_star
    curveH A 1 →L[ℂ] sheafH A hu starPlane 1 := by
  let _ := curveTopology A
  let _ := oneTopology A hu circular_star
  exact (sheafOne A hu circular_star).symm.toContinuousLinearMap.comp
    ((Kazama.insert (circular_star hu)).comp (basisTop A).symm.toContinuousLinearMap)

theorem onClassesTop_apply (x : curveH A 1) :
    let _ := curveTopology A
    let _ := oneTopology A hu circular_star
    onClassesTop A hu x = onClasses A hu starPlane x := by
  let _ := curveTopology A
  let _ := oneTopology A hu circular_star
  exact (sheafOne A hu circular_star).symm_apply_eq.mpr (in_basis A hu x).symm

def classesEquiv (d : Bound u) :
    let _ := curveTopology A
    let _ := oneTopology A hu circular_star
    curveH A 1 ≃L[ℂ] sheafH A hu starPlane 1 := by
  let _ := curveTopology A
  let _ := oneTopology A hu circular_star
  exact (basisTop A).symm.trans ((quotient (circular_star hu) hu d).symm.trans
    (sheafOne A hu circular_star).symm)

theorem classesEquiv_apply (d : Bound u) (x : curveH A 1) :
    let _ := curveTopology A
    let _ := oneTopology A hu circular_star
    classesEquiv A hu d x = onClasses A hu starPlane x := onClassesTop_apply A hu x

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
