module

public import Oka.AnalyticSpaceGlueLocal

/-! Realizability on sections and a unique global morphism from locally analytic point data. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Stein.Open OpenPart


namespace PointData
variable {W X Y Z : AnalyticSpace}

variable {d : ∀ x : X, PointData x Y} (r : Locally d)

theorem sections :
    GermFamily.Realizable (R := X.R) (S := Y.R) (f := base r) (fun x => (d x).hom) := by
  intro V s x
  obtain ⟨U,h,f,e⟩ := r x.val
  let P := Transfer.pre f.base V
  have b (y : U) : f.base y = (d y.val).target := congrArg target (e y)
  have i : up U P ≤ Transfer.pre (base r) V := by
    rintro _ ⟨y,k,rfl⟩
    change (d y.val).target ∈ V
    rw [← b y]
    exact k
  let p : U := ⟨x.val,h⟩
  have k : p ∈ P := by
    change f.base p ∈ V
    rw [b]
    exact x.property
  let a : Coeff X.R (up U P) := pull f.lift.σ V s
  refine ⟨up U P,i,⟨p,k,rfl⟩,a,?_⟩
  rintro ⟨_,y,q,rfl⟩
  have t : f.base y ∈ V := q
  refine (fromOpen_germ X.R U y q a).symm.trans ?_
  exact (congrArg (fromOpen X.R U y) (pullAt_germ f.lift y t s).symm).trans
    (agreement (e y) t (i (show y.val ∈ up U P from ⟨y,q,rfl⟩)) s)

theorem data : MorphismData (X := X) (Y := Y) (base r) (fun x => (d x).hom) :=
  ⟨sections r,values r,constants r⟩

def morphism (r : Locally d) := (data r).morphism

theorem realized (x : X) : (morphism r).data x = d x :=
  congrArg (PointData.mk _) ((data r).stalkMap x)

include r in
theorem realize : ∃! f : X ⟶ Y, ∀ x, f.data x = d x :=
  ⟨morphism r,realized r,fun _ h => hom_ext fun x => (h x).trans (realized r x).symm⟩
end PointData
end Oka.Grauert.AnalyticSpace
