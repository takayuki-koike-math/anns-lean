module

public import ANNS.ChapterIII.CartanSpace

/-! # ANNS III.2.157 and III.2.165, pp.498, 508. Holomorphic hulls, Stein
spaces and Cartan A and B in the notation of Chapters II and III. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 585000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)}


/-- A nonsingular Stein space (III.2.157), with the complex space hypothesis
supplied separately as for `NonSingular` and `SteinSpace`. -/
def SteinManifold (R : LocRingSpC) : Prop :=
  SteinSpace R ∧ NonSingular R

theorem definition_2_157 (h : IsComplexSpace R) :
    SteinSpace R ↔
    (∀ K : Set R.space, IsCompact K → IsCompact
      {x : R.space | ∀ s : Sections R.space ⊤,
        normValue (R := R) s x ≤ sSup (normValue (R := R) s '' K)}) ∧
      SeparatesPoints R := by
  have e (K : Set R.space) (k : IsCompact K) :
      HolomorphicHull R K =
        {x : R.space | ∀ s : Sections R.space ⊤,
          normValue (R := R) s x ≤ sSup (normValue (R := R) s '' K)} :=
    Set.ext (mem_hull_iff_sup h k)
  exact ⟨fun t ↦ ⟨fun K k ↦ (e K k) ▸ t.1 K k,t.2⟩,
    fun t ↦ ⟨fun K k ↦ (e K k).symm ▸ t.1 K k,t.2⟩⟩

theorem theorem_2_165 (h : IsComplexSpace R) (a : SteinSpace R) (l : Coherent M) :
    Cartan.GlobalGeneration M ∧ Cartan.PositiveVanishing M :=
  cartan h a l

theorem theorem_2_165_A (h : IsComplexSpace R) (a : SteinSpace R) (l : Coherent M)
    (x : R.space) :
    ∃ (k : ℕ) (s : Fin k → Sec M ⊤),
      Submodule.span (ringAt (structureSheaf R) x)
        (Set.range fun j ↦ germ M (x := x) (U := ⊤) trivial (s j)) = ⊤ :=
  (theorem_2_165 h a l).1 x

theorem theorem_2_165_B (h : IsComplexSpace R) (a : SteinSpace R) (l : Coherent M)
    (q : ℕ) (e : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M) :=
  (theorem_2_165 h a l).2 q e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
