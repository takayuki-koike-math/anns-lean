module

public import Oka.AnalyticSpaceImageAllChange

/-! Stability of the proper image under arbitrary base change is equivalent to universal epimorphy of the canonical map onto the image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (h : IsProperMap f.base)

namespace BaseChange

include sq in
theorem epi_of_cone {T : AnalyticSpace} (a : T ⟶ X) (b : T ⟶ Z) [Epi b]
    (w : a ≫ f = b ≫ k) : Epi g := by
  have c : Epi (sq.lift a b w ≫ g) := by rw [sq.lift_snd]; infer_instance
  exact epi_of_epi (sq.lift a b w) g

theorem epi_comp_mono (l : Y ⟶ W) [Mono l] :
    Epi (pullback.snd (f ≫ l) (k ≫ l)) ↔ Epi (pullback.snd f k) := by
  constructor
  · intro _
    apply epi_of_cone (FibreProduct.canonical f k) (pullback.fst (f ≫ l) (k ≫ l))
        (pullback.snd (f ≫ l) (k ≫ l))
    apply (cancel_mono l).mp
    rw [Category.assoc,Category.assoc,pullback.condition]
  intro _
  apply epi_of_cone (FibreProduct.canonical (f ≫ l) (k ≫ l))
    (pullback.fst f k) (pullback.snd f k)
  rw [← Category.assoc,pullback.condition,Category.assoc]

end BaseChange

namespace ProperImage

theorem induced_square :
    IsPullback j (core g (BaseChange.proper sq h) ≫ comparison sq h)
      (core f h) ((ideal f h).map k) := by
  have b : IsPullback ((ideal f h).map k) ((ideal f h).inverse k).inclusion
      (inclusion f h) k := ((ideal f h).isPullback k).flip
  apply IsPullback.of_bot _ _ b
  · rw [Category.assoc,comparison_fac,factorization,factorization]
    exact sq
  rw [Category.assoc,comparison_over,map_core]

theorem epi_core_iff :
    Epi (core g (BaseChange.proper sq h) ≫ comparison sq h) ↔
      IsIso (comparison sq h) := by
  constructor
  · intro _
    have := epi_of_epi (core g (BaseChange.proper sq h)) (comparison sq h)
    have := (comparison_closed sq h).mono
    exact UnitMap.iso_of_bimorphism _ (comparison_closed sq h).proper
  intro _
  infer_instance

theorem stable_iff_core : Stable f h ↔ BaseChange.UniversallyEpic (core f h) := by
  constructor
  · intro a D i
    have t : Epi (pullback.snd f (i ≫ inclusion f h)) :=
      epi_over_image _ h (a _ _) ((ideal f h).killed.comp _ i)
    apply (BaseChange.epi_comp_mono (f := core f h) (k := i) (inclusion f h)).mp
    exact (congrArg (fun q : X ⟶ Y => Epi (pullback.snd q (i ≫ inclusion f h)))
      (factorization f h)).mpr t
  intro a D i
  let s := FibreProduct.canonical f i
  exact (epi_core_iff s h).mp (a.stable (induced_square s h)).epi
end ProperImage
end Oka.Grauert.AnalyticSpace
