module

public import Oka.AnalyticSpacePointPost
public import Oka.AnalyticSpaceCoordinatesMorphism

/-! Equality on a neighbourhood is stable under restriction and can be tested in affine coordinates. -/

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

def AgreeNear (f g : X ⟶ Y) (x : X) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ OpenPart.inclusion U ≫ f = OpenPart.inclusion U ≫ g

open OpenPart

theorem AgreeNear.of_post {f g : X ⟶ Y} (i : Y ⟶ Z) [Mono i]
    (h : AgreeNear (f ≫ i) (g ≫ i) x) : AgreeNear f g x := by
  obtain ⟨U,k,t⟩ := h
  exact ⟨U,k,(cancel_mono i).mp (by rw [Category.assoc,Category.assoc,t])⟩

theorem AgreeNear.of_open {f g : X ⟶ Y} {U : Opens X} {p : U}
    (h : AgreeNear (inclusion U ≫ f) (inclusion U ≫ g) p) : AgreeNear f g p.val := by
  obtain ⟨V,k,t⟩ := h
  let W := Open.up U V
  let j := OpenPart.restrict (show W ≤ U from Open.up_le U)
  have v (q : W) : j.base q ∈ V := by
    rw [show j.base q = (⟨q.val,Open.up_le U q.property⟩ : U) from restrict_base _ q]
    exact (Open.up_mem U _).mp q.property
  refine ⟨W,(Open.up_mem U p).mpr k,?_⟩
  have r := congrArg (fun b => lift V j v ≫ b) t
  simpa only [← Category.assoc,lift_comp,j,restrict_comp] using r

theorem Coordinates.near {f g : X ⟶ Coordinates.space I} (e : f.data x = g.data x) :
    AgreeNear f g x := by
  have h (i : I) : global X.R x (Coordinates.tuple f i) =
      global X.R x (Coordinates.tuple g i) :=
    (Coordinates.tuple_germ f x i).symm.trans
      ((PointData.agreement e trivial trivial (Coordinates.coord i)).trans
        (Coordinates.tuple_germ g x i))
  choose V hv l r k using fun i => StalkRing.common (h i)
  obtain ⟨U,_,hu,w⟩ := Thickening.refine_all (show x ∈ (⊤ : Opens X) from trivial) hv
  refine ⟨U,hu,?_⟩
  apply (Coordinates.equivalence _ I).injective
  funext i
  change ρ X.R (Open.cut U ⊤) (Coordinates.tuple f i) =
    ρ X.R (Open.cut U ⊤) (Coordinates.tuple g i)
  have t := congrArg (ρ X.R ((show Open.up U (Open.down U ⊤) ≤ U from Open.up_le U).trans (w i))) (k i)
  rw [Transfer.rr,Transfer.rr] at t
  exact t
end Oka.Grauert.AnalyticSpace
