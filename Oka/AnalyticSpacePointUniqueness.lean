module

public import Oka.AnalyticSpaceAgreeNear
public import Oka.AnalyticSpaceCoordinatesChart

/-! Morphisms that agree at a single point and on its local ring agree on an open neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticChart
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}

open OpenPart

theorem near_of_data {f g : X ⟶ Y} (l : f.data x = g.data x) : AgreeNear f g x := by
  have e : f.base x = g.base x := congrArg PointData.target l
  obtain ⟨V,h,I,t,D,j,b⟩ := Coordinates.locally_embeddable (f.base x)
  let U := pre f.base V ⊓ pre g.base V
  have hx : x ∈ U := ⟨h,show g.base x ∈ V from e ▸ h⟩
  let p : U := ⟨x,hx⟩
  let i := inclusion U
  let a := lift V (i ≫ f) (fun y : U => y.property.1)
  let c := lift V (i ≫ g) (fun y : U => y.property.2)
  have ha : a ≫ inclusion V = i ≫ f := lift_comp _ _ _
  have hc : c ≫ inclusion V = i ≫ g := lift_comp _ _ _
  have u : a.data p = c.data p := by
    apply PointData.post_inj _ (immersion V).embedding.injective
      (fun y => ((immersion V).stalk y).surjective)
    rw [PointData.post_data,PointData.post_data,ha,hc,
      ← PointData.pre_data i f (show i.base p = x from rfl),
      ← PointData.pre_data i g (show i.base p = x from rfl),l]
  let k := j ≫ inclusion D
  have _ : Mono j := b.mono
  have w : AgreeNear (a ≫ k) (c ≫ k) p := by
    apply Coordinates.near
    rw [← PointData.post_data,← PointData.post_data,u]
  have r : AgreeNear (a ≫ inclusion V) (c ≫ inclusion V) p := by
    obtain ⟨W,m,q⟩ := w.of_post k
    exact ⟨W,m,by rw [← Category.assoc,← Category.assoc,q]⟩
  rw [ha,hc] at r
  exact AgreeNear.of_open (p := p) r

theorem near_iff_data {f g : X ⟶ Y} : AgreeNear f g x ↔ f.data x = g.data x := by
  refine ⟨?_,near_of_data⟩
  rintro ⟨U,h,t⟩
  let p : U := ⟨x,h⟩
  apply PointData.pre_inj ((immersion U).stalk p).injective
  have a := PointData.pre_data (inclusion U) f (show (inclusion U).base p = x from rfl)
  exact a.trans ((congrArg (fun k : OpenPart.space U ⟶ Y => k.data p) t).trans
    (PointData.pre_data (inclusion U) g (show (inclusion U).base p = x from rfl)).symm)
end Oka.Grauert.AnalyticSpace
