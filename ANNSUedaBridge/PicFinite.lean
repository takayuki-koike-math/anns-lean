module

public import ANNSUedaBridge.GermFrames
public import ANNSUedaBridge.FormalJetMap
public import ANNSUedaBridge.PicCohomologyIso

/-! # ANNS IV.6.10. The finite Picard map and global frames. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
set_option Elab.async false
namespace AnalyticPicard
variable {n : ℕ} (A : Atlas C)

theorem apply_composite {G M N : Type*} [Group G] [AddCommGroup M] [AddCommGroup N]
    (u : G →* Multiplicative M) (v : M →+ N) (a : G) :
    ((AddMonoidHom.toMultiplicative v).comp u a).toAdd = v (u a).toAdd := rfl

def finiteMap (C : Set X) (n : ℕ) : (along C).HOne →+ (jetUnits C n).HOne :=
  (along C).induce (jetUnits C n) (fun p => jet p n) (jet_regular n)

def Atlas.jetCycle (n : ℕ) : Cycle (jetUnits C n) A.base :=
  A.cycle.transform (jetUnits C n) (fun p => jet p n) (jet_regular n)

/-- Restriction pₙ in the cohomological model for the finite-jet Picard group. -/
def restrictionH (C : Set X) (n : ℕ) :
    Picard C →* Multiplicative (jetUnits C n).HOne :=
  (AddMonoidHom.toMultiplicative (finiteMap C n)).comp (AnalyticPicard.toH C)

theorem restriction_at (n : ℕ) :
    (restrictionH C n A.classOf).toAdd = (A.jetCycle n).cohomology := by
  refine (apply_composite (G := Picard C) (M := (along C).HOne) (N := (jetUnits C n).HOne)
    (AnalyticPicard.toH C) (finiteMap C n) A.classOf).trans ?_
  refine (congrArg (finiteMap C n) (toH_at A)).trans ?_
  exact (A.cycle.transformed (jetUnits C n) (fun p => jet p n) (jet_regular n)).symm

theorem restriction_one : restrictionH C n A.classOf = 1 ↔ A.line.JetTrivial C n := by
  rw [← Multiplicative.toAdd.injective.eq_iff,restriction_at]
  change (A.jetCycle n).cohomology = 0 ↔ _
  rw [Cycle.zero_iff_glues]
  constructor
  · rintro ⟨u,hu⟩
    let s : A.line.JetSection C n :=
      ⟨fun i => (toUnit (u i)).val,fun i j p hi hj =>
        congrArg (fun z : JetUnit p n => z.toMul.val) (hu i j p hi hj)⟩
    exact ⟨s,fun i => (toUnit (u i)).isUnit⟩
  rintro ⟨s,hs⟩
  refine ⟨fun i => ofUnit (hs i).unit,fun i j p hi hj => ?_⟩
  exact Additive.toMul.injective (Units.ext (s.eqn i j p hi hj))

end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
