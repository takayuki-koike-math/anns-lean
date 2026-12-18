module

public import Oka.AnnihilatorSupport
public import Oka.AnalyticSpaceAnnihilatorPull
public import Oka.AnalyticSpaceBaseFlatPoint

/-! The closed support defined by the annihilator commutes with flat base change, including for every higher direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart StalkModule ComplexStalk
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N : SheafOfModules.{0} X.R}

theorem ClosedIdeal.of_inverse {F : ClosedIdeal Y} {G : ClosedIdeal X}
    (f : X ⟶ Y) (e : G = F.inverse f) :
    ∃ p : G.space ⟶ F.space, IsPullback G.inclusion p f F.inclusion := by
  subst G
  exact ⟨_,F.isPullback f⟩

theorem annihilator_locus (m : Coherent X.R M) : (annihilator m).locus = moduleSupport M :=
  StalkAnnihilator.support X.scalars m.1

theorem support_square (j : W ⟶ X) (m : Coherent X.R M) (l : ∀ w, BaseChange.FlatAt j w) :
    ∃ p : (annihilator (BaseChange.coherent_pull j m)).space ⟶ (annihilator m).space,
      IsPullback (annihilator (BaseChange.coherent_pull j m)).inclusion p j
        (annihilator m).inclusion :=
  ClosedIdeal.of_inverse j (annihilator_pull j m l)

namespace BaseChange
variable (sq : IsPullback j g f k) (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ∀ z, FlatAt k z) (q : ℕ)

include l

theorem annihilator_image :
    annihilator (coherent_image sq h m q) = (annihilator (on_support f h m q)).inverse k :=
  ClosedIdeal.ext fun z => annihilator_at sq h m z (l z) q

theorem support_image_square :
    ∃ p : (annihilator (coherent_image sq h m q)).space ⟶
      (annihilator (on_support f h m q)).space,
    IsPullback (annihilator (coherent_image sq h m q)).inclusion p k
      (annihilator (on_support f h m q)).inclusion :=
  ClosedIdeal.of_inverse k (annihilator_image sq h m l q)

include sq h m in
theorem support_image :
    moduleSupport ((image g q).obj ((pull j).obj M)) =
      k.base ⁻¹' moduleSupport ((image f q).obj M) := by
  rw [← annihilator_locus (coherent_image sq h m q),
    ← annihilator_locus (on_support f h m q),annihilator_image sq h m l q,
    ClosedIdeal.inverse_locus]
end BaseChange
end Oka.Grauert.AnalyticSpace
