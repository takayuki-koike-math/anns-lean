module

public import Oka.AnalyticSpaceImageContraction
public import Oka.AnalyticSpaceBaseCanonical
public import Oka.AnalyticSpaceTestRealize
public import Oka.SharpKrull

/-! Exact proper image comparison over every closed restriction is detected on finite local tests. -/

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

/-- Cyclic purity, modulo the equations of the image, tested on all stalks over a point at once. -/
def ExactAt (f : X ⟶ Y) (y : Y) : Prop :=
  ∀ I : Ideal (Y.LocalRing y), contraction f y I = equations f y ⊔ I

theorem sup_le (f : X ⟶ Y) (h : IsProperMap f.base) (y : Y) (I : Ideal (Y.LocalRing y)) :
    equations f y ⊔ I ≤ contraction f y I := by
  rw [← contraction_bot f h y]
  exact sup_le_iff.mpr ⟨contraction_mono f y bot_le,le_contraction f y I⟩

include h in
theorem exact_at_iff (y : Y) :
    ExactAt f y ↔ ∀ I : Ideal (Y.LocalRing y), I ≠ ⊤ →
      (∃ n : ℕ, StalkRing.maximal Y.T y ^ n ≤ I) →
      contraction f y I = equations f y ⊔ I := by
  refine ⟨fun p I _ _ => p I,fun t I => le_antisymm ?_ (sup_le f h y I)⟩
  let m := StalkRing.maximal Y.T y
  have m0 : m ≠ ⊤ := by
    rw [show m = _ from StalkRing.maximal_eq Y.T Y.atlas y]
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  rw [← Nullstellensatz.intersection m m0 (equations f y ⊔ I)]
  apply le_iInf
  intro n
  rw [sup_assoc]
  by_cases u : I ⊔ m ^ n = ⊤
  · rw [u,sup_top_eq]
    exact le_top
  rw [← t _ u ⟨n,le_sup_right⟩]
  exact contraction_mono f y le_sup_left

include sq h in
theorem closed_at (a : ClosedImmersion k) (z : Z) :
    equations g z = Ideal.map (k.stalkMap z) (equations f (k.base z)) ↔
      contraction f (k.base z) (RingHom.ker (k.stalkMap z)) =
        equations f (k.base z) ⊔ RingHom.ker (k.stalkMap z) := by
  rw [← (Ideal.comap_injective_of_surjective (k.stalkMap z) (a.onto z)).eq_iff,
    comap_eq sq h a z,Ideal.comap_map_of_surjective' _ (a.onto z)]

theorem closed_iff (a : ClosedImmersion k) :
    IsIso (comparison sq h) ↔
      ∀ z : Z, contraction f (k.base z) (RingHom.ker (k.stalkMap z)) =
        equations f (k.base z) ⊔ RingHom.ker (k.stalkMap z) := by
  rw [comparison_iso_iff,square_iff]
  constructor
  · intro t z
    exact (closed_at sq h a z).mp (congrArg (fun F : ClosedIdeal Z => F.ideal z) t)
  intro p
  exact ClosedIdeal.ext fun z => (closed_at sq h a z).mpr (p z)
end ProperImage
end Oka.Grauert.AnalyticSpace
