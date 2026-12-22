module

public import ANNS.ChapterIII.OkaAnalyticSpace
public import ANNS.ChapterIII.OkaModelValues
public import ANNS.ChapterIII.OkaModelComparison
public import Oka.AnalyticSpaceProductReduced

/-! # ANNS III.2.71–72. Analytic arrows into reduced models with arbitrary complex source -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
open Oka.Transfer (pre)
variable {R T S L : LocRingSpC}
variable {X Y : Oka.Grauert.AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    [T2Space U] [LocallyCompactSpace U] [SecondCountableTopology U]
    [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]
    {A : Oka.Stein.Functions U} {B : Oka.Stein.Functions V}

theorem section_eq {f g : S ⟶ R} (e : f = g) (D : Opens R.space)
    (i : (Opens.map f.val.base).obj D ≤ (Opens.map g.val.base).obj D)
    (s : Sections R.space D) :
    f.val.c.app (op D) s = S.space.presheaf.map (homOfLE i).op (g.val.c.app (op D) s) := by
  subst g
  rw [show (homOfLE i).op = 𝟙 _ from rfl,CategoryTheory.Functor.map_id]
  rfl

theorem faithful {p q : X ⟶ Y} (h : OkaSpace.map p = OkaSpace.map q) : p = q := by
  apply AnalyticSpace.Hom.section_ext
  · exact fun x => congrArg (fun m : OkaSpace.object X ⟶ OkaSpace.object Y => m.val.base x) h
  intro D i s
  exact section_eq h D i s

variable (h : IsComplexSpace S) (a : Grauert.Atlas A)
  (f : S ⟶ OkaSpace.object (ofReduced a))

def underlying :
    Grauert.Map (ThickModel.functions h) A f.val.base := by
  apply Grauert.Map.ofPull
  intro D s
  exact ⟨(ThickModel.projection S).hom.app (op (pre f.val.base D))
    (f.val.c.app (op D) s),fun x =>
      (ThickModel.value_eq (R := S) (U := pre f.val.base D) x (f.val.c.app (op D) s) h).trans
        ((LocRingSpC.remark_3_95 f (V := D) x s).trans
          (OkaSpace.section_value (ofReduced a) (U := D) ⟨f.val.base x.val,x.property⟩ s))⟩

def lift : Layers.Lift (ThickModel.thickening h) (unthick A) (underlying h a f) where
  σ := Modules.mapRing (ThickModel.ringed f)
  square := by
    intro D s
    apply (ThickModel.functions h).ext
    intro x
    refine (ThickModel.value_eq (R := S) (U := pre f.val.base D) x
      (f.val.c.app (op D) s) h).trans ?_
    exact (LocRingSpC.remark_3_95 f (V := D) x s).trans
      ((OkaSpace.section_value (ofReduced a) (U := D) ⟨f.val.base x.val,x.property⟩ s).trans ((underlying h a f).ev s x).symm)

def arrow : OkaSpace.analytic h ⟶ ofReduced a :=
  ⟨f.val.base,underlying h a f,lift h a f,(AnalyticChart.preserves_iff _).mpr f.property⟩

theorem arrow_eq : OkaSpace.map (arrow h a f) = f := rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
