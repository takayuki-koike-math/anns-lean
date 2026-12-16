module

public import ANNS.ChapterIII.CoherentDefinition
public import Oka.FirstCoherence

/-! # ANNS III.1.41. Oka I for the structure sheaf on any open subset of ℂⁿ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII

open Coherence

/-- Holomorphic functions on the open subspace, viewed as a sheaf of rings.
The fixed Oka release uses its local scalar representatives on the full space. -/
abbrev holomorphicSheaf {n : ℕ} (Ω : Opens (Fin n → ℂ)) : RingSheaf Ω :=
  Oka.AnalyticSheaf.structureSheaf (E := Fin n → ℂ) Ω

/-- ANNS v1.2, Theorem III.1.41, p.388. The comparison with the definition
in terms of actual stalks is the reverse implication in III.1.36. -/
theorem theorem_1_41 (n : ℕ) (Ω : Opens (Fin n → ℂ)) :
    CoherentRing (holomorphicSheaf Ω) :=
  (coherentRing_iff_oka _).mpr (Oka.AnalyticSheaf.oka_first n Ω)

theorem theorem_1_41_zero (Ω : Opens (Fin 0 → ℂ)) :
    CoherentRing (holomorphicSheaf Ω) :=
  theorem_1_41 0 Ω

theorem theorem_1_41_relations {n : ℕ} (Ω : Opens (Fin n → ℂ))
    (V : Opens Ω) {q : ℕ} (s : Fin q → Coeff (holomorphicSheaf Ω) V) :
    LocallyFinitelyGenerated (Relations (SheafOfModules.unit (holomorphicSheaf Ω)) (U := V) s) :=
  (theorem_1_41 n Ω).2 V q s

end ANNS.ChapterIII
