module

public import Oka.ForsterReducedCoordinates
public import Oka.EmbeddingDimension

/-! The local ambient dimension bounds the local embedding dimension of the reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

theorem ChartsLE.reduced (D : ChartsLE X d) : EmbeddingDimensionLE X.A d := by
  intro x
  obtain ⟨U,h,I,t,r,V,j,k⟩ := D x
  let f := j ≫ OpenPart.inclusion V
  let e := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb r)
  let b := Function.extend e (axisOn f) (fun _ => 0)
  let P := Stein.project e
  have l (y : U) : P (fun i => X.A.ev y (b i)) = (f.base y).val := by
    funext i
    exact (congrArg (X.A.ev y) (e.injective.extend_apply (axisOn f)
      (fun _ => 0) i)).trans (axisOn_val f y i)
  refine ⟨U,h,b,?_⟩
  intro W w a
  obtain ⟨g,hg,u⟩ := chart_rep_open f h (ambient_onto j k _) w a
  refine ⟨g ∘ P,hg.comp_of_eq (P.analyticAt _) (l ⟨x,h⟩),?_⟩
  filter_upwards [u] with y hy
  intro s v
  exact (hy s v).trans (congrArg g (l ⟨y,s⟩)).symm

theorem ChartsLE.global (D : ChartsLE X d) (H : IsStein X.A) :
    LocalDimensionLE X.A d := D.reduced.global H
end Oka.Grauert.Forster
