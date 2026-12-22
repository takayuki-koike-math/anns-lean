module

public import ANNS.ChapterIII.KazamaCechZero

/-! # ANNS III.2.199. Restricting the fibre commutes with the two-chart differential -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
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
variable (A : Windows a) (p : stable u U) (q : stable u V) (h : V ≤ U)

def cutBand (h : V ≤ U) (r R : ℝ) : Band U r R →L[ℂ] Band V r R :=
  restrictBand le_rfl le_rfl h

theorem read_cutBand (f : Band U r R) (x : patch V r R) :
    readBand (cutBand h r R f) x = readBand f ⟨x.val,x.property.1,h x.property.2⟩ :=
  read_restrict le_rfl le_rfl h f x

theorem rep_cutBand (f : Band U r R) (hz : z ∈ annulus r R) (hw : w ∈ V) :
    rep (cutBand h r R f) (z,w) = rep f (z,w) :=
  (read_eq _ ⟨(z,w),hz,hw⟩).symm.trans ((read_cutBand h f ⟨(z,w),hz,hw⟩).trans
    (read_eq f ⟨(z,w),hz,h hw⟩))

theorem mean_cutBand (i : 0 < r) (j : r < R) (f : Band U r R) :
    bandMean i j (cutBand h r R f) = restrict h (bandMean i j f) := by
  apply values_ext
  intro w
  exact (mean_restrict i j i j le_rfl le_rfl h f w).trans (cut_eval h _ w).symm

def cutE0 : E0 A U →L[ℂ] E0 A V :=
  (cutBand h A.l A.M).prodMap (cutBand h A.m A.top)
def cutE1 : E1 A U →L[ℂ] E1 A V :=
  (cutBand h A.m A.M).prodMap (cutBand h A.l A.h)

theorem differential_cut (f : E0 A U) :
    differential A q (cutE0 A h f) = cutE1 A h (differential A p f) := by
  apply Prod.ext
  · apply band_ext
    intro x
    change readBand (differential A q (cutE0 A h f)).1 x =
      readBand (cutBand h _ _ (differential A p f).1) x
    rw [read_cutBand,middle_apply,middle_apply]
    exact congrArg₂ (· - ·)
      (rep_cutBand h f.2 (z:=x.val.1) ⟨x.property.1.1,x.property.1.2.trans A.max_lt_top⟩
        x.property.2)
      (rep_cutBand h f.1 (z:=x.val.1) ⟨A.lm.trans x.property.1.1,x.property.1.2⟩ x.property.2)
  apply band_ext
  intro x
  change readBand (differential A q (cutE0 A h f)).2 x =
    readBand (cutBand h _ _ (differential A p f).2) x
  rw [read_cutBand,seam_apply,seam_apply]
  exact congrArg₂ (· - ·)
    (rep_cutBand h f.2 (A.shift_seam x.property.1) (q _ x.property.2))
    (rep_cutBand h f.1 (z:=x.val.1) ⟨x.property.1.1,x.property.1.2.trans A.below⟩ x.property.2)

theorem difference_cut (g : E1 A U) :
    differenceMean A (cutE1 A h g) = restrict h (differenceMean A g) := by
  change bandMean A.pos A.seam (cutBand h _ _ g.2) -
    bandMean A.mpos A.middle (cutBand h _ _ g.1) = _
  rw [mean_cutBand,mean_cutBand,differenceMean_eq,map_sub]

def restrictOne : One A p →L[ℂ] One A q where
  toLinearMap := (differential A p).range.mapQ (differential A q).range
    (cutE1 A h).toLinearMap (by
      rintro _ ⟨f,rfl⟩
      exact ⟨cutE0 A h f,differential_cut A p q h f⟩)
  cont := (differential A p).range.isQuotientMap_mkQ.continuous_iff.mpr
    ((differential A q).range.continuous_mkQ.comp (cutE1 A h).continuous)

theorem cut_match (f : H0 A p) : differential A q (cutE0 A h f.val) = 0 := by
  rw [differential_cut A p q,show differential A p f.val = 0 from f.property,map_zero]

def restrictZero : H0 A p →L[ℂ] H0 A q :=
  ((cutE0 A h).comp (LinearMap.ker (differential A p).toLinearMap).subtypeL).codRestrict _
    (cut_match A p q h)

theorem cut_fixed (f : Fixed p) : operator q (restrict h f.val) = 0 := by
  rw [← restrict_op p q,show operator p f.val = 0 from f.property,map_zero]

def restrictFixed : Fixed p →L[ℂ] Fixed q :=
  ((restrict h).comp (LinearMap.ker (operator p).toLinearMap).subtypeL).codRestrict _
    (cut_fixed p q h)

end ANNS.ChapterIII.Kazama.Suspension
