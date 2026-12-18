module

public import Oka.RelativeFlatnessLocus
public import Oka.AnalyticSpaceBaseFlat
public import Oka.FibreDimensionLocalRing

/-! The closed fibre ring and the relative regularity condition on a coherent sheaf stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

open IsLocalRing

def fibreCut (f : X ⟶ Y) (x : X) : Ideal (X.LocalRing x) :=
  (maximalIdeal (Y.LocalRing (f.base x))).map (f.stalkMap x)

abbrev SliceRing (f : X ⟶ Y) (x : X) := X.LocalRing x ⧸ fibreCut f x

theorem fibreCut_le (f : X ⟶ Y) (x : X) :
    fibreCut f x ≤ maximalIdeal (X.LocalRing x) := by
  let _ := f.local x
  rw [fibreCut,Ideal.map_le_iff_le_comap,maximalIdeal_comap]

theorem sliceLocal (f : X ⟶ Y) (x : X) : IsLocalRing (SliceRing f x) := by
  let _ : Nontrivial (SliceRing f x) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (fibreCut_le f x))
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

def RegularAt (f : X ⟶ Y) (n : ℕ) (x : X) : Prop :=
  let _ := sliceLocal f x
  BaseChange.FlatAt f x ∧ HasParameters (SliceRing f x) n

theorem RegularAt.closed (t : RegularAt f n x) :
    let _ := sliceLocal f x
    let _ := (f.stalkMap x).toAlgebra
    Depth.ClosedFibre (Y.LocalRing (f.base x)) (X.LocalRing x) (SliceRing f x) n := by
  let _ := sliceLocal f x
  let _ := (f.stalkMap x).toAlgebra
  exact ⟨Ideal.Quotient.mk_surjective,Ideal.mk_ker,t.2⟩

def orderAt (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (k : ℕ) (x : X) : Prop :=
  let _ := (f.stalkMap x).toAlgebra
  Depth.Relative (Y.LocalRing (f.base x)) (X.LocalRing x) (SliceRing f x)
    (G X.scalars M x) k

theorem order_zero (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (x : X) :
    orderAt f M 0 x ↔ FlatOver f.lift M X.scalars x := by
  let _ := (f.stalkMap x).toAlgebra
  exact Depth.relative_zero (R := X.LocalRing x) (A := Y.LocalRing (f.base x))
    (B := SliceRing f x) (L := G X.scalars M x)
end Oka.Grauert.AnalyticSpace.RelativeFlatness
