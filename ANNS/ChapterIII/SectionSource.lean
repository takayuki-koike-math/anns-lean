module

public import ANNS.ChapterIII.SectionAmbient

/-! # III.2.166. Simultaneous ambient coordinates on a common open subset -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1610000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
open scoped Oka.Grauert.Cut.Charts

/-- A family of coefficients on U coming from an ambient space. -/
structure Source (X : AnalyticSpace) (U : Opens X) where
  P : Ambient
  V : Opens X
  f : OpenPart.space V ⟶ P.obj
  D : Opens P
  inside : U ≤ Open.up V (pre f.base D)

namespace Source

variable (C B : Source X U)

abbrev E := C.P.functions C.D

abbrev coeff : C.E →+* Coeff X.R U := read C.f C.D C.inside

def restrict (k : W ≤ U) : Source X W :=
  ⟨C.P,C.V,C.f,C.D,k.trans C.inside⟩

theorem coeff_restrict (k : W ≤ U) (a : C.E) :
    (C.restrict k).coeff a = ρ X.R k (C.coeff a) :=
  (read_restrict C.f C.D C.inside k a).symm

abbrev sub : U ≤ C.V := C.inside.trans (Open.up_le C.V)

abbrev arrow : OpenPart.space U ⟶ C.P.obj := enter C.sub ≫ C.f

theorem domain : U ≤ Open.up U (pre C.arrow.base C.D) :=
  enter_inside C.sub C.inside

theorem read_arrow (a : C.E) : read C.arrow C.D C.domain a = C.coeff a :=
  enter_pull C.sub C.inside C.domain (pull C.f.lift.σ C.D a)

abbrev pair : OpenPart.space U ⟶ (C.P.product B.P).obj :=
  ReducedProduct.pair C.P.atlas B.P.atlas C.arrow B.arrow

abbrev left : (C.P.product B.P).obj ⟶ C.P.obj :=
  ReducedProduct.left C.P.atlas B.P.atlas

abbrev right : (C.P.product B.P).obj ⟶ B.P.obj :=
  ReducedProduct.right C.P.atlas B.P.atlas

abbrev region : Opens (C.P.product B.P) :=
  pre (C.left B).base C.D ⊓ pre (C.right B).base B.D

theorem land : U ≤ Open.up U (pre (C.pair B).base (C.region B)) := by
  intro x hx
  apply (Open.up_mem U ⟨x,hx⟩).mpr
  exact ⟨(Open.up_mem U ⟨x,hx⟩).mp (C.domain hx),
    (Open.up_mem U ⟨x,hx⟩).mp (B.domain hx)⟩

def common : Source X U := ⟨C.P.product B.P,U,C.pair B,C.region B,C.land B⟩

abbrev first : C.E →+* (C.common B).E :=
  Ambient.changeCoeff (C.left B) inf_le_left

abbrev second : B.E →+* (C.common B).E :=
  Ambient.changeCoeff (C.right B) inf_le_right

theorem first_coeff (a : C.E) : (C.common B).coeff (C.first B a) = C.coeff a :=
  (compose_read (C.pair B) (C.left B) C.arrow (ReducedProduct.pair_left _ _ _ _)
    inf_le_left (C.land B) C.domain a).trans (C.read_arrow a)

theorem second_coeff (a : B.E) : (C.common B).coeff (C.second B a) = B.coeff a :=
  (compose_read (C.pair B) (C.right B) B.arrow (ReducedProduct.pair_right _ _ _ _)
    inf_le_right (C.land B) B.domain a).trans (B.read_arrow a)

theorem first_continuous : Continuous (C.first B) :=
  Ambient.continuous_change (C.left B) inf_le_left

theorem second_continuous : Continuous (C.second B) :=
  Ambient.continuous_change (C.right B) inf_le_right

end Source

end ANNS.ChapterIII.SectionTopology
