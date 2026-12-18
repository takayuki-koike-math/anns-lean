module

public import Oka.QuotientSpaceInverse
public import Oka.SquareArtinCartesian

/-! The inverse-image square is a topological pullback with commuting morphisms of the actual structure sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.QuotientSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence IdealFamily Cartan BaseSquare
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable (u : Layers.Lift T D g) (F : Ideals S)
variable (a : Atlas A) (b : Atlas B) (h : Local F)

theorem square : Commutes u.σ (vertical u F a b h).σ
    (total u F a h).σ (base D F b h).σ where
  square _ := rfl
  scalars U s := (Transfer.ρ_id _).trans (compat u F a b h U s).symm

theorem cartesian : Cartesian (square u F a b h) where
  graph := graph u F
  points := points u F a b

include a b h
theorem proper [T2Space Y] [LocallyCompactSpace Y] (hf : IsProperMap f) :
    IsProperMap (toBase u F) := by
  let _ := ClosedQuotient.locally_compact D F b h
  exact cartesian_proper (square u F a b h) (cartesian u F a b h) hf

theorem fibre_bijective (p : zeros F) :
    Function.Bijective (onFibre (square u F a b h) p) :=
  cartesian_bijective _ p (cartesian u F a b h)
end Oka.Grauert.QuotientSpace
