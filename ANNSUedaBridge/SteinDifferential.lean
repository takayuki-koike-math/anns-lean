module

public import ANNSUedaBridge.LimitQuotient
public import ANNSUedaBridge.PanelStageHomeo

/-! # ANNS IV.1.41. The two systems of spaces and the coboundary in (278). -/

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

def cocycles : Sequence where
  E n := (S.panels n).cycles
  poly n := complex_polynormable ↥(S.panels n).cycles
  move _ _ l := S.res l
  same _ := S.res_self
  chain _ _ _ h l := S.res_trans h l

theorem vertices_poly (n : ℕ) : PolynormableSpace ℂ (S.panels n).Vertices := by
  let _ : ContinuousSMul ℝ (S.panels n).Vertices := IsScalarTower.continuousSMul ℂ
  exact complex_polynormable _

def vertices : Sequence where
  E n := (S.panels n).Vertices
  poly n := S.vertices_poly n
  move _ _ l := S.resZero l
  same _ _ := by
    funext i
    apply Subtype.ext
    ext x
    rfl
  chain _ _ _ _ _ _ := rfl

/-- The differential from 0-cochains to 1-cocycles in (278). -/
def differential : Differential S.vertices S.cocycles where
  d n := (S.panels n).boundary
  natural _ _ l := S.res_commutes l

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
