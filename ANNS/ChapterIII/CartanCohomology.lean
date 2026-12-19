module

public import ANNS.ChapterIII.CartanSections
public import ANNS.ChapterII.UnderlyingComparison
public import Oka.SteinCartan

/-! # ANNS III.2.162, III.2.165. Theorem B for the right derived functor of II.3.61 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan

open Coherence ANNS.ChapterII
open Set
variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
variable {U : Opens X} {M : SheafOfModules.{0} R} {A : Oka.Stein.Functions X}

/-- This uses the actual right-derived section functor of ANNS II.3.61. -/
def PositiveVanishing (M : SheafOfModules.{0} R) : Prop :=
  ∀ q : ℕ, 0 < q → IsZero ((sheafCohomology (TopCat.of X) R ⊤ q).obj M)

/-- The additive comparison of II.3.66 suffices for detecting zero objects. -/
theorem vanishing_iff (M : SheafOfModules.{0} R) (q : ℕ) :
    IsZero ((sheafCohomology (TopCat.of X) R ⊤ q).obj M) ↔
      Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  let e := Underlying.compare (X := TopCat.of X) M q
  constructor
  · intro h
    exact e.surjective.subsingleton
  · intro h
    have : Subsingleton (Sheaf.H ((Underlying.forgetAb (X := TopCat.of X) R).obj M) q) := h
    exact e.injective.subsingleton

theorem ab [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (T : Oka.Stein.Thickening R A) (a : Oka.Stein.IsStein A) (h : Coherent M) :
    GlobalGeneration M ∧ PositiveVanishing M :=
  ⟨(compact_generation T a h).point, fun q hq ↦
    (vanishing_iff M q).mpr ((T.cartan a ((coherent_iff_oka M).mp h)).2 q hq)⟩

end ANNS.ChapterIII.Cartan

