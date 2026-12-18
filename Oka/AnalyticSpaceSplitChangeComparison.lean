module

public import Oka.AnalyticSpaceSplitChangeSquare
public import Oka.AnalyticSpaceSteinComparison

/-! The analytic comparison for split extensions is invertible exactly when the changed projection is Stein and the ordinary base change map is invertible. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension


namespace Split
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M : SheafOfModules.{0} X.R} (m : Coherent X.R M) (h : SteinProjection f)

theorem changed_first_eq :
    SteinChange.first (changed_square sq m) (factorization m f h)
      (cartesian (direct_coherent m f h.proper) k) = changed_first sq m h := by
  let t := cartesian (direct_coherent m f h.proper) k
  apply t.hom_ext
  · exact (t.lift_fst _ _ _).trans (changed_along sq m h).symm
  exact (t.lift_snd _ _ _).trans (changed_proj sq m h).symm

theorem changed_stein :
    SteinProjection (changed_first sq m h) ↔ SteinProjection g ∧
      IsIso (BaseChange.change sq 0 M) :=
  (stein_iff _ _ g (BaseChange.ordinary sq M)).trans
    (and_congr_right' (BaseChange.ordinary_iso sq M))

variable {T : AnalyticSpace} {a : space (back_coherent m j) ⟶ T} {b : T ⟶ Z}
variable (u : IsSteinFactorization (proj (back_coherent m j) ≫ g) a b)

abbrev comparison : T ⟶ space (back_coherent (direct_coherent m f h.proper) k) :=
  SteinChange.comparison (changed_square sq m) (factorization m f h)
    (cartesian (direct_coherent m f h.proper) k) u

theorem comparison_iso_iff :
    IsIso (comparison sq m h u) ↔ SteinProjection g ∧ IsIso (BaseChange.change sq 0 M) := by
  rw [comparison,SteinChange.iso_iff,changed_first_eq sq m h,changed_stein sq m h]

theorem comparison_bijective : Function.Bijective (comparison sq m h u).base :=
  SteinChange.bijective _ _ _ _
end Split
end Oka.Grauert.AnalyticSpace
