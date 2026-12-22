module

public import ANNS.ChapterIII.KazamaTransport

/-! # ANNS III.2.199. The actual two-chart differential, its projection and splitting -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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
variable (A : Windows a) (p : stable u U)

abbrev E0 (A : Windows a) (U : Opens ℂ) := Band U A.l A.M × Band U A.m A.top
abbrev E1 (A : Windows a) (U : Opens ℂ) := Band U A.m A.M × Band U A.l A.h

theorem seamFit : Fits a A.l A.h A.m A.top :=
  ⟨A.nz,(A.middle.trans A.width).le,le_rfl⟩

def differential (p : stable u U) : E0 A U →L[ℂ] E1 A U :=
  let π : E0 A U →L[ℂ] Band U A.l A.M := ContinuousLinearMap.fst ℂ _ _
  let σ : E0 A U →L[ℂ] Band U A.m A.top := ContinuousLinearMap.snd ℂ _ _
  let mid := (restrictBand le_rfl A.max_lt_top.le le_rfl).comp σ -
    (restrictBand A.lm.le le_rfl le_rfl).comp π
  let seam := (pull (seamFit A) (u:=u) (V:=U) (fun _ hw => p _ hw)).comp σ -
    (restrictBand le_rfl A.below.le le_rfl).comp π
  mid.prod seam

theorem middle_apply (f : E0 A U) (x : patch U A.m A.M) :
    readBand (differential A p f).1 x =
      rep f.2 x.val - rep f.1 x.val := by
  change readBand (restrictBand le_rfl A.max_lt_top.le le_rfl f.2 -
    restrictBand A.lm.le le_rfl le_rfl f.1) x = _
  rw [map_sub,ContinuousMap.sub_apply,read_restrict,read_restrict,read_eq,read_eq]

theorem seam_apply (f : E0 A U) (x : patch U A.l A.h) :
    readBand (differential A p f).2 x =
      rep f.2 (twist a u x.val) - rep f.1 x.val := by
  change readBand (pull (seamFit A) (u:=u) (V:=U) (fun _ hw => p _ hw) f.2 -
    restrictBand le_rfl A.below.le le_rfl f.1) x = _
  rw [map_sub,ContinuousMap.sub_apply,read_pull,read_restrict,read_eq,read_eq]
  rfl

def differenceMean : E1 A U →L[ℂ] Space U :=
  (bandMean A.pos A.seam).comp (ContinuousLinearMap.snd ℂ _ _) -
    (bandMean A.mpos A.middle).comp (ContinuousLinearMap.fst ℂ _ _)

theorem differenceMean_eq (g : E1 A U) :
    differenceMean A g = bandMean A.pos A.seam g.2 - bandMean A.mpos A.middle g.1 := rfl

def seamOnly : Space U →L[ℂ] E1 A U :=
  (0 : Space U →L[ℂ] Band U A.m A.M).prod (embed A.l A.h)

theorem average_seam (f : Space U) : differenceMean A (seamOnly A f) = f := by
  change bandMean A.pos A.seam (embed A.l A.h f) - bandMean A.mpos A.middle (0:Band U A.m A.M) = f
  rw [mean_embed,map_zero,sub_zero]

theorem average_differential (f : E0 A U) :
    differenceMean A (differential A p f) = operator p (bandMean A.mpos A.second f.2) := by
  apply values_ext
  intro w
  change values U (bandMean A.pos A.seam
    (pull (seamFit A) (u:=u) (V:=U) (fun _ hw => p _ hw) f.2 -
    restrictBand le_rfl A.below.le le_rfl f.1) -
    bandMean A.mpos A.middle (restrictBand le_rfl A.max_lt_top.le le_rfl f.2 -
    restrictBand A.lm.le le_rfl le_rfl f.1)) w = _
  simp only [map_sub,ContinuousMap.sub_apply]
  rw [mean_pull A.mpos A.second,mean_restrict A.pos A.first,
    mean_restrict A.mpos A.second,mean_restrict A.pos A.first,values_formula]
  exact sub_sub_sub_cancel_right _ _ _

def diagonal : Space U →L[ℂ] E0 A U :=
  (embed A.l A.M).prod (embed A.m A.top)

theorem differential_diagonal (f : Space U) :
    differential A p (diagonal A f) = seamOnly A (operator p f) := by
  have e (s t : ℝ) (x : patch U s t) :
      rep (embed s t f) x.val = values U f ⟨x.val.2,x.property.2⟩ :=
    (read_eq _ x).symm.trans (read_embed f x)
  apply Prod.ext
  · apply band_ext
    intro x
    rw [middle_apply]
    change rep (embed A.m A.top f) x.val - rep (embed A.l A.M f) x.val = 0
    exact sub_eq_zero.mpr ((e _ _ ⟨x.val,⟨x.property.1.1,x.property.1.2.trans A.max_lt_top⟩,
      x.property.2⟩).trans (e _ _ ⟨x.val,⟨A.lm.trans x.property.1.1,x.property.1.2⟩,x.property.2⟩).symm)
  apply band_ext
  intro x
  rw [seam_apply]
  change rep (embed A.m A.top f) (twist a u x.val) - rep (embed A.l A.M f) x.val =
    readBand (embed _ _ (operator p f)) x
  rw [read_embed,values_formula]
  exact congrArg₂ (· - ·)
    (e _ _ ⟨twist a u x.val,A.shift_seam x.property.1,p _ x.property.2⟩)
    (e _ _ ⟨x.val,⟨x.property.1.1,x.property.1.2.trans A.below⟩,x.property.2⟩)

end ANNS.ChapterIII.Kazama.Suspension
