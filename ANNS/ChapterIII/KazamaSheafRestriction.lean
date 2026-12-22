module

public import ANNS.ChapterIII.KazamaCohomologyZero
public import ANNS.ChapterIII.KazamaDerivedRestriction

/-! # ANNS III.2.199. Naturality for the right derived functor and continuity of restriction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule

variable (d : Circular V) (h : V ≤ U)
include h in
theorem first_mono : firstRegion A hu V ≤ firstRegion A hu U := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨hx.1,h hx.2⟩,rfl⟩

include h in
theorem second_mono : secondRegion A hu V ≤ secondRegion A hu U := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨hx.1,h hx.2⟩,rfl⟩

include h in
theorem intersection_mono : intersection A hu V ≤ intersection A hu U :=
  inf_le_inf (first_mono A hu h) (second_mono A hu h)

set_option maxRecDepth 5500 in
theorem connecting_cut (s : O A hu (intersection A hu U)) :
    restriction A hu h 1 (connecting A hu U s) =
      connecting A hu V (rst (ringModule A hu) (intersection_mono A hu h) s) :=
  obstruction_cut (X:=base A hu) (ringModule A hu) (first_mono A hu h) (second_mono A hu h) s

theorem overlaps_cut (s : O A hu (intersection A hu U)) :
    overlaps A hu d (rst (ringModule A hu) (intersection_mono A hu h) s) =
      cutE1 A h (overlaps A hu c s) := by
  let t := rst (ringModule A hu) (intersection_mono A hu h) s
  apply Prod.ext
  · apply band_ext
    intro x
    exact (read_mid A hu d t x).trans
      ((read_cutBand h (overlaps A hu c s).1 x).trans
        (read_mid A hu c s ⟨x.val,x.property.1,h x.property.2⟩)).symm
  apply band_ext
  intro x
  exact (read_seam A hu d t x).trans
    ((read_cutBand h (overlaps A hu c s).2 x).trans
      (read_seam A hu c s ⟨x.val,x.property.1,h x.property.2⟩)).symm

theorem representOne_cut (g : E1 A U) :
    restriction A hu h 1 (representOne A hu c g) =
      representOne A hu d (cutE1 A h g) := by
  obtain ⟨s,rfl⟩ := (overlapIso A hu c).surjective g
  change restriction A hu h 1 (representOne A hu c (overlaps A hu c s)) =
    representOne A hu d (cutE1 A h (overlaps A hu c s))
  rw [representOne_overlap,connecting_cut,← overlaps_cut A hu c d h,representOne_overlap]

theorem sheafOne_natural (s : sheafH A hu U 1) :
    let _ := oneTopology A hu c
    let _ := oneTopology A hu d
    sheafOne A hu d (restriction A hu h 1 s) =
      Kazama.res (c hu) (d hu) h (sheafOne A hu c s) := by
  let _ := oneTopology A hu c
  let _ := oneTopology A hu d
  obtain ⟨g,rfl⟩ := representOne_onto A hu c s
  rw [representOne_cut A hu c d h,sheafOne_apply,sheafOne_apply]
  exact congrArg (proj (d hu)) (difference_cut A h g)

def restrictH1 :
    let _ := oneTopology A hu c
    let _ := oneTopology A hu d
    sheafH A hu U 1 →L[ℂ] sheafH A hu V 1 := by
  let _ := oneTopology A hu c
  let _ := oneTopology A hu d
  exact (sheafOne A hu d).symm.toContinuousLinearMap.comp
    ((Kazama.res (c hu) (d hu) h).comp (sheafOne A hu c).toContinuousLinearMap)

theorem restrictH1_apply (s : sheafH A hu U 1) :
    let _ := oneTopology A hu c
    let _ := oneTopology A hu d
    restrictH1 A hu c d h s = restriction A hu h 1 s := by
  let _ := oneTopology A hu c
  let _ := oneTopology A hu d
  exact (sheafOne A hu d).symm_apply_eq.mpr (sheafOne_natural A hu c d h s).symm

def restrictH0 :
    let _ := zeroTopology A hu c
    let _ := zeroTopology A hu d
    sheafH A hu U 0 →L[ℂ] sheafH A hu V 0 := by
  let _ := zeroTopology A hu c
  let _ := zeroTopology A hu d
  exact (sheafZero A hu d).symm.toContinuousLinearMap.comp
    ((restrictFixed (c hu) (d hu) h).comp (sheafZero A hu c).toContinuousLinearMap)

theorem restrictH0_apply (s : sheafH A hu U 0) :
    let _ := zeroTopology A hu c
    let _ := zeroTopology A hu d
    restrictH0 A hu c d h s = restriction A hu h 0 s := by
  let _ := zeroTopology A hu c
  let _ := zeroTopology A hu d
  exact (sheafZero A hu d).symm_apply_eq.mpr (sheafZero_natural A hu c d h s).symm

end ANNS.ChapterIII.Kazama.Suspension

