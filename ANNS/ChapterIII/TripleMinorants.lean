module

public import ANNS.ChapterIII.TripleBarrier
public import ANNS.ChapterIII.PshSliceSupport
public import ANNS.ChapterIII.MeanRigidity
public import ANNS.ChapterIII.PluriharmonicParts

/-! # ANNS III.2.92. Plurisubharmonicity on the branch locus and the supporting real linear forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.TriplePoint

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical


open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Strict

variable {z x y v : H 2} {t r δ : ℝ}

theorem barrier_psh : Psh univ (Plane.ofReal barrier) := by
  apply of_slice_support isOpen_univ (Plane.upper_iff.mpr barrier_cont.continuousOn.upperSemicontinuousOn)
  intro x _ v _
  by_cases h : poly x = 0
  · refine ⟨univ,isOpen_univ,mem_univ _,_,constant _ (↑(0:ℝ)),?_,?_⟩
    · exact congrArg (fun r : ℝ ↦ (r : WithBot ℝ)) (barrier_vanish h).symm
    · exact fun _ _ ↦ WithBot.coe_le_coe.mpr (barrier_nonneg _)
  have ho : IsOpen {z | poly z ≠ 0} :=
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun z ↦ (poly_analytic z).continuousAt)
      continuous_const
  exact ⟨_,ho,h,_,StrictOn.psh (fun _ hy ↦ strict_off hy),rfl,fun _ _ ↦ le_rfl⟩

def supporting (c : ℝ) (x : H 2) := c * (x 0).re

theorem supporting_psh (c : ℝ) : Psh univ (Plane.ofReal (supporting c)) := by
  apply ((Mollifier.lemma_2_84 isOpen_univ).mp _).1
  intro x _
  have ha : AnalyticAt ℂ (fun z : H 2 ↦ (c:ℂ) * z 0) x :=
    analyticAt_const.mul (coord x 0)
  apply (holomorphic ha).re.congr
  filter_upwards with y
  simp [supporting,Hypersurface.lift]

end ANNS.ChapterIII.Plurisubharmonic.TriplePoint
