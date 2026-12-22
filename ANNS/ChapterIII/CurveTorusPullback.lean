module

public import ANNS.ChapterIII.CurveModelPullback
public import ANNS.ChapterIII.CurveReferencePositivity

/-! # ANNS v1.2 p.516. The projective forms for the two compact models -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open KodairaEmbedding KodairaEmbedding.RootForms KodairaEmbedding.MetricTransfer
open HolBundle.Presentation.Hodge
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry HolBundle.Presentation.Hodge
open ANNS.Projective CurveReference WeierstrassPlane
open AnalyticGeometry.CurveIndex AnalyticGeometry.Potentials.FlatLines
open scoped LinearAlgebra.Projectivization

variable {Y : Type} [TopologicalSpace Y] {B : Atlas Y}

def biholoMap (e : A.Biholo B) : TopCat.of X ⟶ TopCat.of Y :=
  (Atlas.morphism e.hol).val.base

theorem pull_chern_model (e : A.Biholo B) (M : HolBundle.Object B 1) (g : M.data.Metric) :
    (pullMetric e M g).chernReal ⊤ =
      M.data.pullReal (M.data.pullObject e.hol).data (F:=biholoMap e) e.hol ⊤ 2
        (g.chernReal ⊤) :=
  (MetricTransfer.pull_chern (X:=TopCat.of X) (Y:=TopCat.of Y) (F:=biholoMap e)
    (M:=M) (L:=M.data.pullObject e.hol) (immersion e) (CurveReference.identity _) g).symm

theorem model_fs (e : A.Biholo B) (M : HolBundle.Object B 1) (g : M.data.Metric)
    {f : Y → Space n} (hi : B.Immersion (standard n) f)
    (he : g.chernReal ⊤ = fs M hi) :
    reframe (M.data.pullObject e.hol) L ((pullMetric e M g).chernReal ⊤) =
      fs L (hi.comp (immersion e)) := by
  rw [pull_chern_model,he]
  refine (reframe_pull (K:=M.data.pullObject e.hol) (L:=L) M (F:=biholoMap e) e.hol _).trans ?_
  exact twice_pull (X:=TopCat.of X) (Y:=TopCat.of Y) (Z:=TopCat.of (Space n)) L M (dualLine n)
    (F:=biholoMap e) (G:=asMap hi) e.hol hi.regular ((QuotientLine.metric n).chernReal ⊤)

theorem sphere_chern (s : A.Biholo (standard 1)) :
    reframe (sphereLine s) L ((sphereMetric s).chernReal ⊤) = fs L (immersion s) := by
  rw [sphereMetric,pull_chern_model]
  exact reframe_pull (K:=sphereLine s) (L:=L) (dualLine 1) (F:=biholoMap s) s.hol _

theorem restricted_chern (Λ : PeriodPair) :
    (restrictedFS Λ).chernReal ⊤ = fs (hyperplane Λ) (param_immersion Λ) :=
  (MetricTransfer.pull_chern (X:=TopCat.of (Torus Λ)) (Y:=TopCat.of (Space 2))
    (F:=asMap (param_immersion Λ)) (M:=dualLine 2) (L:=hyperplane Λ)
    (param_immersion Λ) (identityLine Λ) (QuotientLine.metric 2)).symm

theorem elliptic_chern (Λ : PeriodPair) (e : A.Biholo (torusAtlas Λ)) :
    reframe (ellipticLine Λ e) L ((ellipticMetric Λ e).chernReal ⊤) =
      fs L ((param_immersion Λ).comp (immersion e)) :=
  model_fs L e _ _ (param_immersion Λ) (restricted_chern Λ)

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
