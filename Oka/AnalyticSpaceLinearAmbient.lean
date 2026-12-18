module

public import Oka.AnalyticSpaceLinearSolutions
public import Oka.AnalyticSpaceLinearZeros
public import Oka.AnalyticSpacePatchProduct

/-! A trivial analytic affine bundle over an open subspace classifies maps into the open together with a tuple of functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan SplitExtension StalkModule Stein.Thickening LocalRank


namespace LinearSpace.MatrixChart
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable {s : I → Sec M U} {j : V ≤ U} {r : J → Row Y.R I V}
variable {f : T ⟶ Y} {z : I → Coeff T.R ⊤}

open ProductPatch

abbrev ambient (V : Opens Y) (I : Type) [Fintype I] :=
  ProductPatch.space (OpenPart.space (X := Y) V) (Coordinates.space I)

abbrev proj (V : Opens Y) (I : Type) [Fintype I] : ambient V I ⟶ Y :=
  left _ _ ≫ OpenPart.inclusion V

theorem inside (V : Opens Y) (I : Type) [Fintype I] : Lands (proj V I) V :=
  fun x => ((left _ _).base x).property

def axes (V : Opens Y) (I : Type) [Fintype I] : I → Coeff (ambient V I).R ⊤ :=
  Coordinates.tuple (right _ _)

theorem ext {a b : T ⟶ ambient V I} (e : a ≫ proj V I = b ≫ proj V I)
    (t : ∀ i, pull a.lift.σ ⊤ (axes V I i) = pull b.lift.σ ⊤ (axes V I i)) :
    a = b := by
  apply jointly_monic
  · apply (cancel_mono (OpenPart.inclusion V)).mp
    rw [Category.assoc,Category.assoc]
    exact e
  exact (Coordinates.equivalence T I).injective (funext t)

theorem pair (h : Lands f V) (z : I → Coeff T.R ⊤) :
    ∃ a : T ⟶ ambient V I, a ≫ proj V I = f ∧ ∀ i, pull a.lift.σ ⊤ (axes V I i) = z i := by
  let l := OpenPart.lift V f h
  let r := Coordinates.morphism z
  let a := ProductPatch.pair l r
  refine ⟨a,?_,fun i => ?_⟩
  · exact (Category.assoc a _ _).symm.trans
      ((congrArg (· ≫ OpenPart.inclusion V) (pair_left l r)).trans (OpenPart.lift_comp _ _ _))
  exact (congrArg (fun k => Coordinates.tuple k i) (pair_right l r)).trans
    (congrFun (Coordinates.tuple_morphism z) i)
end LinearSpace.MatrixChart
end Oka.Grauert.AnalyticSpace
