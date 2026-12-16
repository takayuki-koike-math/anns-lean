module

public import ANNS.ChapterIII.Relations

/-! # ANNS Definition III.1.36 and the finite-type definition in Oka 0.64.0 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

/-- Definition III.1.36 expressed with tuples of sections and actual stalks.
Both lengths range over all natural numbers, including zero. -/
def Coherent (M : SheafOfModules.{0} R) : Prop :=
  LocallyFinitelyGenerated M ∧ ∀ (V : Opens X) (q : ℕ) (s : Fin q → Sec M V),
    LocallyFinitelyGenerated (Relations M s)

/-- The ring sheaf, regarded as a left module over itself. -/
abbrev CoherentRing (R : RingSheaf X) := Coherent (SheafOfModules.unit R)

theorem relations_iff (s : I → Sec M U) :
    LocallyFinitelyGenerated (Relations M s) ↔
      (kernel (columns M s)).IsFiniteType :=
  Slice.locallyFinitelyGenerated_iff _

theorem morphism_iff (φ : SheafOfModules.free (R := R.over U) I ⟶ M.over U) :
    LocallyFinitelyGenerated (Relations M (Oka.Transfer.cols M U φ)) ↔
      (kernel φ).IsFiniteType := by
  rw [relations_iff,columns_cols]

/-- The two definitions have the same strength on every ringed space.
In particular, a single finite presentation would not suffice here. -/
theorem coherent_iff_oka (M : SheafOfModules.{0} R) :
    Coherent M ↔ Oka.AnalyticSheaf.Coherent R M := by
  constructor
  · intro h
    refine ⟨isFiniteType_of_local h.1, fun V q φ ↦ ?_⟩
    exact (morphism_iff φ).mp (h.2 V q _)
  · intro h
    exact ⟨local_of_isFiniteType h.1,
      fun V q s ↦ (relations_iff s).mpr (h.2 V q _)⟩

theorem coherentRing_iff_oka (R : RingSheaf X) :
    CoherentRing R ↔ Oka.AnalyticSheaf.Coherent R (SheafOfModules.unit R) :=
  coherent_iff_oka _

/-- The arbitrary finite index version, via the standard reindexing in Oka. -/
theorem Coherent.relations [Fintype I] [DecidableEq I] (h : Coherent M)
    (s : I → Sec M U) : LocallyFinitelyGenerated (Relations M s) := by
  apply (relations_iff _).mpr
  apply Oka.Transfer.kernel_of_solved
  rw [cols_columns]
  exact Oka.Transfer.solved M U ((coherent_iff_oka _).mp h) s

theorem empty_spans (M : SheafOfModules.{0} R) (V : Opens X) :
    Spans M (Fin.elim0 : Fin 0 → Sec M V) ↔
      ∀ (x : X), x ∈ V → Subsingleton (fiber M x) := by
  rw [spans_iff]
  constructor
  · intro h x hx
    have all (z : fiber M x) : (0 : fiber M x) = z := by
      obtain ⟨a,ha⟩ := h x hx z
      simpa using ha
    exact ⟨fun y z ↦ (all y).symm.trans (all z)⟩
  · intro h x hx z
    exact ⟨0,(h x hx).elim _ _⟩

end ANNS.ChapterIII.Coherence

namespace ANNS.ChapterIII
open Coherence
variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}

/-- ANNS v1.2, p.384. The comparison theorem attached to the definition. -/
theorem definition_1_36 (M : SheafOfModules.{0} R) :
    Coherent M ↔ Oka.AnalyticSheaf.Coherent R M :=
  coherent_iff_oka M

end ANNS.ChapterIII
