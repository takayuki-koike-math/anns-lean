module

public import Oka.AnalyticSpaceBaseStructure
public import Oka.AnalyticSpaceAnnihilatorSupport

/-! A canonical map between analytic images for every base change of a proper map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace ProperImage
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (h : IsProperMap f.base)

theorem inverse_le :
    ((ideal f h).inverse k).ideal ≤ (ideal g (BaseChange.proper sq h)).ideal := by
  apply (killed_iff g _ _).mp
  apply ((ideal f h).inverse_iff k g).mpr
  rw [← sq.w]
  exact ClosedIdeal.Killed.comp (ideal f h) (f := f) (to_kernel f) j

theorem lifts : (ideal f h).Killed (inclusion g (BaseChange.proper sq h) ≫ k) := by
  apply ((ideal f h).inverse_iff k _).mp
  exact fun z => (inverse_le sq h _).trans ((ideal g (BaseChange.proper sq h)).killed z)

def map : space g (BaseChange.proper sq h) ⟶ space f h :=
  (ideal f h).descend _ (lifts sq h)

theorem map_over :
    map sq h ≫ inclusion f h = inclusion g (BaseChange.proper sq h) ≫ k :=
  (ideal f h).descend_comp _ _

theorem map_core :
    j ≫ core f h = core g (BaseChange.proper sq h) ≫ map sq h := by
  apply (cancel_mono (inclusion f h)).mp
  rw [Category.assoc,Category.assoc,factorization,map_over,← Category.assoc,factorization,sq.w]

theorem inverse_locus :
    (ideal g (BaseChange.proper sq h)).locus = ((ideal f h).inverse k).locus := by
  rw [ClosedIdeal.inverse_locus,locus,locus]
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨j.base w,base_apply sq.w w⟩
  rintro ⟨x,e⟩
  obtain ⟨w,_,t⟩ := BaseChange.pair sq x z e
  exact ⟨w,t⟩
end ProperImage
end Oka.Grauert.AnalyticSpace
