module

public import ANNSUedaBridge.SteinAdmissible
public import ANNSUedaBridge.PanelQuotient

/-! # ANNS IV.1.36. The comparison of kernels on the actual stage quotients. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions Panels
open scoped Panels Functions
namespace Shrinking.SteinSequence
variable (S : SteinSequence C)

open scoped QuotientGroup

def stageMap (l : n ≤ m) : (S.panels n).Cohom →ₗ[ℂ] (S.panels m).Cohom :=
  (S.panels n).boundaries.mapQ (S.panels m).boundaries (S.res l).toLinearMap (by
    rintro _ ⟨b,rfl⟩
    exact ⟨S.resZero l b,(S.res_commutes l b).symm⟩)

theorem stageMap_apply (l : n ≤ m) (v : (S.panels n).cycles) :
    S.stageMap l ((S.panels n).toCohom v) = (S.panels m).toCohom (S.res l v) := rfl

theorem stageMap_continuous (l : n ≤ m) : Continuous (S.stageMap l) := by
  apply (S.panels n).boundaries.isQuotientMap_mkQ.continuous_iff.mpr
  exact (S.panels m).boundaries.isQuotientMap_mkQ.continuous.comp (S.res l).continuous

theorem stageMap_germ (l : n ≤ m) (x : (S.panels n).Cohom) :
    (S.panels m).germ (S.stageMap l x) = (S.panels n).germ x := by
  obtain ⟨v,rfl⟩ := (S.panels n).boundaries.mkQ_surjective x
  exact S.res_class l v

theorem ker_eq_iff (l : n < m) :
    S.Admissible l ↔ (S.panels n).germ.ker = (S.stageMap l.le).ker := by
  constructor
  · intro h
    ext x
    obtain ⟨v,rfl⟩ := (S.panels n).boundaries.mkQ_surjective x
    exact (show (S.panels n).toGerm v = 0 ↔ (S.panels m).onWhole (S.res l.le v) = 0 from
      SetLike.ext_iff.mp h v).trans ((S.panels m).toCohom_zero _).symm
  intro h
  apply Submodule.ext
  intro v
  exact (show (S.panels n).toGerm v = 0 ↔ (S.panels m).toCohom (S.res l.le v) = 0 from
    SetLike.ext_iff.mp h ((S.panels n).toCohom v)).trans ((S.panels m).toCohom_zero _)

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
