module

public import Oka.AnalyticSpaceReduced
public import Oka.AnalyticPullbackPair

/-! The underlying topological fibre product of an arbitrary categorical pullback, obtained by testing on reduced analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

abbrev FibreSet (f : X ⟶ Y) (k : Z ⟶ Y) :=
  AnalyticPullback.space f.hol k.hol X.atlas Z.atlas

scoped instance compact (f : X ⟶ Y) (k : Z ⟶ Y) :
    LocallyCompactSpace (FibreSet f k) :=
  AnalyticPullback.locally_compact f.hol k.hol X.atlas Z.atlas Y.atlas

abbrev model (f : X ⟶ Y) (k : Z ⟶ Y) :=
  ofReduced (U := FibreSet f k) (AnalyticPullback.atlas f.hol k.hol X.atlas Z.atlas Y.atlas)

def left (f : X ⟶ Y) (k : Z ⟶ Y) : model f k ⟶ X :=
  fromReduced (model f k).atlas
    ((Restriction.holomorphic (product X.atlas Z.atlas) (FibreSet f k)).comp
      (fstMap X.atlas Z.atlas))

def right (f : X ⟶ Y) (k : Z ⟶ Y) : model f k ⟶ Z :=
  fromReduced (model f k).atlas
    ((Restriction.holomorphic (product X.atlas Z.atlas) (FibreSet f k)).comp
      (sndMap X.atlas Z.atlas))

theorem comm (f : X ⟶ Y) (k : Z ⟶ Y) : left f k ≫ f = right f k ≫ k :=
  reduced_ext (AnalyticPullback.square_points f.hol k.hol X.atlas Z.atlas)

def back : model f k ⟶ W := sq.lift _ _ (comm f k)

def compare : W.reduction ⟶ model f k :=
  ofMap W.atlas (model f k).atlas
    (AnalyticPullback.pairing f.hol k.hol X.atlas Z.atlas W.atlas j.hol g.hol (base_apply sq.w))

theorem comp_back : compare sq ≫ back sq = redMap W := by
  apply sq.hom_ext
  · rw [Category.assoc,back,IsPullback.lift_fst]
    exact reduced_ext fun _ => rfl
  rw [Category.assoc,back,IsPullback.lift_snd]
  exact reduced_ext fun _ => rfl

def homeomorph : W ≃ₜ (FibreSet f k) where
  toFun := (compare sq).base
  invFun := (back sq).base
  left_inv := base_apply (comp_back sq)
  right_inv w := by
    apply Subtype.ext
    exact Prod.ext (base_apply (sq.lift_fst _ _ (comm f k)) w)
      (base_apply (sq.lift_snd _ _ (comm f k)) w)
  continuous_toFun := (compare sq).base.hom.continuous
  continuous_invFun := (back sq).base.hom.continuous

include sq
theorem embedding : Topology.IsEmbedding (fun w : W => (j.base w,g.base w)) :=
  Topology.IsEmbedding.subtypeVal.comp (homeomorph sq).isEmbedding

theorem closed : Topology.IsClosedEmbedding (fun w : W => (j.base w,g.base w)) :=
  (isClosed_eq (f.base.hom.continuous.comp continuous_fst)
    (k.base.hom.continuous.comp continuous_snd)).isClosedEmbedding_subtypeVal.comp
      ((homeomorph sq).trans (Homeomorph.setCongr
        (show (FibreSet f k : Set (X × Z)) = {w | f.base w.1 = k.base w.2} from
          Set.ext (AnalyticPullback.mem f.hol k.hol X.atlas Z.atlas)))).isClosedEmbedding

theorem pair (x : X) (z : Z) (e : f.base x = k.base z) :
    ∃ w : W, j.base w = x ∧ g.base w = z := by
  obtain ⟨t,s,r⟩ := AnalyticPullback.points f.hol k.hol X.atlas Z.atlas x z e
  exact ⟨(back sq).base t,(base_apply (sq.lift_fst _ _ (comm f k)) t).trans s,
    (base_apply (sq.lift_snd _ _ (comm f k)) t).trans r⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
