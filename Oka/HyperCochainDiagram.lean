module

public import Oka.HyperMixedCone
public import Oka.HyperRawEdge

/-! A map of short sequences to the image of another short sequence has a compatible map of the two bounded-below cones. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CochainComplex.mappingCone
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 159000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (J : C ⥤ D) [J.Additive]
variable {S : ShortComplex (CochainComplex.Plus D)}
variable {T : ShortComplex (CochainComplex.Plus C)}

structure Diagram (J : C ⥤ D) [J.Additive]
    (S : ShortComplex (CochainComplex.Plus D)) (T : ShortComplex (CochainComplex.Plus C)) where
  left : S.X₁ ⟶ J.mapCochainComplexPlus.obj T.X₁
  middle : S.X₂ ⟶ J.mapCochainComplexPlus.obj T.X₂
  right : S.X₃ ⟶ J.mapCochainComplexPlus.obj T.X₃
  fst : S.f ≫ middle = left ≫ J.mapCochainComplexPlus.map T.f
  snd : S.g ≫ right = middle ≫ J.mapCochainComplexPlus.map T.g

variable {J} (d : Diagram J S T)

def Diagram.under : forgetSeq S ⟶ (forgetSeq T).map (J.mapHomologicalComplex (.up ℤ)) where
  τ₁ := d.left.hom
  τ₂ := d.middle.hom
  τ₃ := d.right.hom
  comm₁₂ := congrArg (fun x => x.hom) d.fst.symm
  comm₂₃ := congrArg (fun x => x.hom) d.snd.symm

def Diagram.across : cone S ⟶ J.mapCochainComplexPlus.obj (cone T) :=
  ObjectProperty.homMk (acrossCone J d.under)

@[reassoc]
theorem Diagram.project :
    projection S ≫ d.right = d.across ≫ J.mapCochainComplexPlus.map (projection T) :=
  (CochainComplex.Plus.ι D).map_injective (across_desc J d.under).symm

@[reassoc]
theorem Diagram.connect :
    Exchange.connect S ≫ d.left⟦(1 : ℤ)⟧' =
      d.across ≫ ShiftedHom.map (Exchange.connect T) J.mapCochainComplexPlus := by
  let H := CochainComplex.Plus.ι D
  apply H.map_injective
  apply (cancel_mono ((H.commShiftIso (1 : ℤ)).hom.app (J.mapCochainComplexPlus.obj T.X₁))).mp
  rw [H.map_comp,H.map_comp,assoc,assoc,H.commShiftIso_hom_naturality,← assoc]
  change ShiftedHom.map (Exchange.connect S) H ≫ (H.map d.left)⟦(1 : ℤ)⟧' =
    H.map d.across ≫ ShiftedHom.map (ShiftedHom.map (Exchange.connect T) J.mapCochainComplexPlus) H
  dsimp only [H]
  rw [connect_ι,map_complex_ι,connect_ι]
  exact across_shift J d.under
end Oka.Grauert.Hyper.Exchange
