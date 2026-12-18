module

public import Oka.AnalyticSpaceGlueRealization

/-! Inclusions of nested open subsets and the resulting compatibility of point data. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace OpenPart
variable {W X Y Z : AnalyticSpace}

variable {U V P : Opens X}

def restrict (i : U ≤ V) : space U ⟶ space V :=
  lift V (inclusion U) (fun x => i x.property)

@[reassoc] theorem restrict_comp (i : U ≤ V) : restrict i ≫ inclusion V = inclusion U :=
  lift_comp _ _ _

theorem restrict_open (i : U ≤ V) : OpenImmersion (restrict i) := by
  apply (immersion V).of_comp
  rw [restrict_comp]
  exact immersion U

theorem restrict_base (i : U ≤ V) (p : U) :
    (restrict i).base p = (⟨p.val,i p.property⟩ : V) := lift_base _ _ _ _

theorem restrict_trans (i : U ≤ V) (j : V ≤ P) : restrict i ≫ restrict j = restrict (i.trans j) := by
  apply (cancel_mono (inclusion P)).mp
  rw [Category.assoc,restrict_comp,restrict_comp,restrict_comp]

theorem restrict_data (i : U ≤ V) (f : space V ⟶ Y) (p : U) :
    PointData.ofOpen (restrict i ≫ f) p = PointData.ofOpen f (⟨p.val,i p.property⟩ : V) := by
  let q : V := ⟨p.val,i p.property⟩
  have a : (restrict i).base p = q := restrict_base i p
  have b : (inclusion V).base q = p.val := rfl
  have c : (restrict i ≫ inclusion V).base p = p.val := base_apply (restrict_comp i) p
  apply PointData.pre_inj ((immersion U).stalk p).1
  rw [PointData.restrict_ofOpen]
  refine (PointData.pre_data (restrict i) f a).symm.trans ?_
  have d := PointData.pre_at (f := restrict i) (g := inclusion V) a b c
    (PointData.ofOpen f q)
  change PointData.pre ((restrict i).atPoint p a)
    (PointData.pre ((inclusion V).stalkMap q) _) = _ at d
  rw [PointData.restrict_ofOpen,at_equal (restrict_comp i) p c rfl] at d
  exact d

theorem local_ext {f g : X ⟶ Y} (h : ∀ x, ∃ U : Opens X, x ∈ U ∧
    inclusion U ≫ f = inclusion U ≫ g) : f = g := by
  apply PointData.hom_ext
  intro x
  obtain ⟨U,e,k⟩ := h x
  exact (PointData.ofOpen_data f (⟨x,e⟩ : U)).symm.trans
    ((congrArg (fun q => PointData.ofOpen q (⟨x,e⟩ : U)) k).trans
      (PointData.ofOpen_data g (⟨x,e⟩ : U)))
end OpenPart
end Oka.Grauert.AnalyticSpace
