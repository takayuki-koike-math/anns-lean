module

public import Oka.AnalyticSpaceGluePoint

/-! Realization of point data that locally come from analytic morphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Stein.Open
variable {W X Y Z : AnalyticSpace}

namespace PointData
open OpenPart
variable {U : Opens X}

def ofOpen (f : space U ⟶ Y) (x : U) : PointData x.val Y :=
  pre (fromOpen X.R U x).toRingHom (f.data x)

theorem restrict_ofOpen (f : space U ⟶ Y) (x : U) :
    pre ((inclusion U).stalkMap x) (ofOpen f x) = f.data x := by
  apply (pre_inj (u := (fromOpen X.R U x).toRingHom) (fromOpen X.R U x).injective)
  unfold ofOpen
  rw [pre_comp]
  apply congrArg (PointData.mk _)
  exact RingHom.ext fun _ => on_stalk U x _

theorem ofOpen_data (f : X ⟶ Y) (x : U) :
    ofOpen (inclusion U ≫ f) x = f.data x.val := by
  apply pre_inj ((immersion U).stalk x).1
  rw [restrict_ofOpen]
  exact (pre_data (inclusion U) f rfl).symm

def Locally (d : ∀ x : X, PointData x Y) : Prop :=
  ∀ x, ∃ U : Opens X, x ∈ U ∧ ∃ f : space U ⟶ Y, ∀ p : U, ofOpen f p = d p.val

variable {d : ∀ x : X, PointData x Y} (r : Locally d)

include r in
theorem continuous : Continuous (fun x => (d x).target) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨V,h,f,k⟩ := r x
  let p : V := ⟨x,h⟩
  have t : (fun y : V => (d y.val).target) = f.base := funext fun y =>
    congrArg target (k y).symm
  change Tendsto _ (𝓝 p.val) (𝓝 (d p.val).target)
  rw [← V.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p,tendsto_map'_iff]
  change Tendsto (fun y : V => (d y.val).target) (𝓝 p) _
  rw [t,← k p]
  exact f.base.hom.continuous.continuousAt

def base (r : Locally d) : TopCat.of X ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨_,continuous r⟩

include r

theorem values (x : X) (s : Y.LocalRing (d x).target) :
    X.residue x ((d x).hom s) = Y.residue (d x).target s := by
  obtain ⟨V,h,f,k⟩ := r x
  let p : V := ⟨x,h⟩
  revert s
  rw [← (show ofOpen f p = d x from k p)]
  intro s
  exact (Locality.open_eval V X.T p (f.stalkMap p s)).trans (f.residue p s)

theorem constants (x : X) (s : ℂ) :
    (d x).hom (Y.scalarAt (d x).target s) = X.scalarAt x s := by
  obtain ⟨V,h,f,k⟩ := r x
  let p : V := ⟨x,h⟩
  rw [← (show ofOpen f p = d x from k p)]
  exact (congrArg (fromOpen X.R V p) ((f.scalar p s).trans
    ((inclusion V).scalar p s).symm)).trans (on_stalk V p _)
end PointData
end Oka.Grauert.AnalyticSpace
