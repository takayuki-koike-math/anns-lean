module

public import Oka.AnalyticSpaceImageUniversalEpi
public import Oka.AnalyticSpaceImageEpiChange

/-! Stability of proper images under all analytic base changes is detected on one-point tests into the original image, with no immersion requirement on the map to the base. -/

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

theorem killed_cancel {p : X ⟶ Y} (a : IsProperMap p.base) [e : Epi p]
    {F : ClosedIdeal Z} {l : Y ⟶ Z} (v : F.Killed (p ≫ l)) : F.Killed l := by
  intro y r hr
  apply RingHom.mem_ker.mpr
  apply (UnitMap.epi_iff_fibres p a).mp e
  intro x d
  subst y
  rw [at_rfl,map_zero,← comp_stalk]
  exact v x hr

def Stable (f : X ⟶ Y) (h : IsProperMap f.base) : Prop :=
  ∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsIso (comparison (FibreProduct.canonical f k) h)

def StableTests (f : X ⟶ Y) (h : IsProperMap f.base) : Prop :=
  ∀ (D : AnalyticSpace) (_ : Subsingleton D) (k : D ⟶ Y), (ideal f h).Killed k →
    Epi (pullback.snd f k)

theorem of_tests (a : StableTests f h) : IsIso (comparison sq h) := by
  rw [comparison_iso_iff,square_iff]
  apply ClosedIdeal.ext
  have d : (ideal g (BaseChange.proper sq h)).ideal ≤ ((ideal f h).inverse k).ideal := by
    apply Infinitesimal.le_iff.mpr
    intro D d i _ t
    have := a D d (i ≫ k) (((ideal f h).inverse_iff k i).mp t)
    apply killed_cancel (BaseChange.pullback_proper f (i ≫ k) h)
    obtain ⟨p,b⟩ := BaseChange.factor_over sq i
    rw [← b]
    exact ClosedIdeal.Killed.comp (ideal g (BaseChange.proper sq h)) (f := g) (to_kernel g) p
  exact congrFun (le_antisymm d (inverse_le sq h))

theorem epi_over_image (a : IsIso (comparison sq h)) (l : (ideal f h).Killed k) :
    Epi g := by
  apply (UnitMap.epi_iff_ideal g (BaseChange.proper sq h)).mpr
  intro z
  rw [(comparison_eq sq h).mp a]
  exact eq_bot_iff.mpr ((Ideal.map_le_iff_le_comap).mpr (l z))

theorem stable_iff_tests : Stable f h ↔ StableTests f h :=
  ⟨fun a _ _ i l => epi_over_image _ h (a _ i) l,
    fun a _ i => of_tests (FibreProduct.canonical f i) h a⟩

theorem stable_iff_epic [Epi f] :
    Stable f h ↔ BaseChange.UniversallyEpic f :=
  forall_congr' fun _ => forall_congr' fun k =>
    (epi_iff_comparison (FibreProduct.canonical f k) h).symm
end ProperImage
end Oka.Grauert.AnalyticSpace
