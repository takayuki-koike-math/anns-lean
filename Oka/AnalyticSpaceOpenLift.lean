module

public import Oka.AnalyticSpaceDescent
public import Oka.OpenLift
public import Oka.RingedArrowScalars

/-! Open inclusions with their complex algebra maps and their local ring isomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Locality Stein.Open


namespace OpenPart
variable {W X Y Z : AnalyticSpace}
variable (U : Opens X)

abbrev incMap : TopCat.of U ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

def hol : Grauert.Map (onOpen X.A U) X.A (incMap U) :=
  Grauert.Map.ofPull fun V t => ⟨ρ X.A.R (Open.cut U V) t,fun _ =>
    X.A.res (Open.cut U V) _ t⟩

def arrow : Ringed.Arrow (Open.ring U X.R) X.R (incMap U) where
  hom := {
    app V := RingCat.ofHom (ρ X.R (Open.cut U V.unop))
    naturality := by
      intro V W i
      ext a
      change ρ X.R (Open.cut U _) (ρ X.R i.unop.le a) =
        ρ X.R (up_mono U (show down U W.unop ≤ down U V.unop from fun _ h => i.unop.le h)) (ρ X.R (Open.cut U _) a)
      rw [Transfer.rr,Transfer.rr] }

def lifting : Layers.Lift (openThick X.T U) X.T (hol U) where
  σ := arrow U
  square V s := by
    apply (onOpen X.A U).ext
    intro p
    refine Eq.trans ?_ ((hol U).ev _ p).symm
    let x : up U (down U V) := ⟨p.val.val,(up_mem U p.val).mpr p.property⟩
    exact (congrArg (X.A.ev x) (X.T.map_res (Open.cut U V) s)).trans
      (X.A.res (Open.cut U V) x (X.T.map V s))

theorem on_stalk (x : U) (s : X.LocalRing x.val) :
    fromOpen X.R U x (pullAt (lifting U) x s) = s := by
  obtain ⟨V,_,h,a,rfl⟩ := StalkRing.repr s (show x.val ∈ (⊤ : Opens X) from trivial)
  have l : incMap U x ∈ V := h
  refine (congrArg (fromOpen X.R U x) (pullAt_germ (lifting U) x l a)).trans ?_
  exact (fromOpen_germ X.R U x (V := down U V) h (ρ X.R (Open.cut U V) a)).trans
    (StalkRing.restrict _ _ _ _)

theorem stalk_iso (x : U) :
    pullAt (lifting U) x = (fromOpen X.R U x).symm.toRingHom := by
  apply RingHom.ext
  intro r
  exact (fromOpen X.R U x).injective ((on_stalk U x r).trans
    ((fromOpen X.R U x).apply_symm_apply r).symm)

theorem linear : Preserves (lifting U) (subScalars U X.scalars) X.scalars := by
  apply (preserves_iff _).mpr
  exact fun _ => rfl
end OpenPart
end Oka.Grauert.AnalyticSpace
