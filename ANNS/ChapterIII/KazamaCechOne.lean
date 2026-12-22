module

public import ANNS.ChapterIII.KazamaDifferential

/-! # ANNS III.2.199. Topological cokernel comparison without a closed range hypothesis -/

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

abbrev One (A : Windows a) (p : stable u U) := E1 A U ⧸ (differential A p).range

def classOne : E1 A U →L[ℂ] One A p :=
  ⟨(differential A p).range.mkQ,(differential A p).range.continuous_mkQ⟩

def descend : One A p →L[ℂ] Coker p where
  toLinearMap := (differential A p).range.mapQ (operator p).range
    (differenceMean A).toLinearMap (by
      rintro _ ⟨f,rfl⟩
      exact ⟨bandMean A.mpos A.second f.2,(average_differential A p f).symm⟩)
  cont := (differential A p).range.isQuotientMap_mkQ.continuous_iff.mpr
    ((operator p).range.continuous_mkQ.comp (differenceMean A).continuous)

def ascend : Coker p →L[ℂ] One A p where
  toLinearMap := (operator p).range.mapQ (differential A p).range (seamOnly A).toLinearMap (by
    rintro _ ⟨f,rfl⟩
    exact ⟨diagonal A f,differential_diagonal A p f⟩)
  cont := (operator p).range.isQuotientMap_mkQ.continuous_iff.mpr
    ((differential A p).range.continuous_mkQ.comp (seamOnly A).continuous)

theorem descend_apply (g : E1 A U) :
    descend A p (classOne A p g) = proj p (differenceMean A g) := rfl

theorem ascend_apply (f : Space U) :
    ascend A p (proj p f) = classOne A p (seamOnly A f) := rfl

theorem rightInverse : RightInverse (ascend A p) (descend A p) := by
  intro x
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  change descend A p (ascend A p (proj p f)) = proj p f
  rw [ascend_apply,descend_apply,average_seam]

variable (c : Circular U) (hu : ‖u‖ = 1)

include c hu in
theorem difference_mem (g : E1 A U) :
    g - seamOnly A (differenceMean A g) ∈ (differential A (c hu)).range := by
  obtain ⟨B,D,b,d,e,k⟩ := coboundary A c hu (regular_rep g.1) (regular_rep g.2)
  refine ⟨(put b,put d),?_⟩
  change differential A (c hu) (put b,put d) = g - seamOnly A (differenceMean A g)
  have eb (x : patch U A.l A.M) : rep (put b) x.val = B x.val :=
    (read_eq _ x).symm.trans (read_put _ x)
  have ed (x : patch U A.m A.top) : rep (put d) x.val = D x.val :=
    (read_eq _ x).symm.trans (read_put _ x)
  apply Prod.ext
  · apply band_ext
    rintro ⟨⟨z,w⟩,hz,hw⟩
    rw [middle_apply]
    change rep (put d) (z,w) - rep (put b) (z,w) = readBand (g.1-0) ⟨(z,w),hz,hw⟩
    rw [sub_zero,read_eq]
    exact (congrArg₂ (· - ·)
      (ed ⟨(z,w),⟨hz.1,hz.2.trans A.max_lt_top⟩,hw⟩)
      (eb ⟨(z,w),⟨A.lm.trans hz.1,hz.2⟩,hw⟩)).trans (e z hz w hw)
  apply band_ext
  rintro ⟨⟨z,w⟩,hz,hw⟩
  rw [seam_apply]
  change rep (put d) (a*z,u*w) - rep (put b) (z,w) =
    readBand (g.2 - embed A.l A.h (differenceMean A g)) ⟨(z,w),hz,hw⟩
  rw [map_sub,ContinuousMap.sub_apply,read_embed,read_eq,differenceMean_eq,map_sub,
    ContinuousMap.sub_apply,mean_apply,mean_apply]
  exact (congrArg₂ (· - ·)
    (ed ⟨(a*z,u*w),A.shift_seam hz,c hu _ hw⟩)
    (eb ⟨(z,w),⟨hz.1,hz.2.trans A.below⟩,hw⟩)).trans (k z hz w hw)

include c hu in
theorem leftInverse : LeftInverse (ascend A (c hu)) (descend A (c hu)) := by
  intro x
  refine Submodule.Quotient.induction_on _ x fun g => ?_
  change ascend A (c hu) (descend A (c hu) (classOne A (c hu) g)) = classOne A (c hu) g
  rw [descend_apply,ascend_apply]
  symm
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (difference_mem A c hu g)

def oneIso : One A (c hu) ≃L[ℂ] Coker (c hu) where
  toFun := descend A (c hu)
  invFun := ascend A (c hu)
  left_inv := leftInverse A c hu
  right_inv := rightInverse A (c hu)
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (descend A (c hu)).continuous
  continuous_invFun := (ascend A (c hu)).continuous

theorem oneIso_apply (g : E1 A U) :
    oneIso A c hu (classOne A (c hu) g) = proj (c hu)
      (bandMean A.pos A.seam g.2 - bandMean A.mpos A.middle g.1) := rfl

theorem oneIso_symm (f : Space U) :
    (oneIso A c hu).symm (proj (c hu) f) = classOne A (c hu) (0,embed A.l A.h f) := rfl

end ANNS.ChapterIII.Kazama.Suspension


