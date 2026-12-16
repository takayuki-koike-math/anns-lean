import ANNS.ChapterIII.OkaFirst

open TopologicalSpace ANNS.ChapterIII ANNS.ChapterIII.Coherence

example (n : ℕ) (Ω : Opens (Fin n → ℂ)) : CoherentRing (holomorphicSheaf Ω) :=
  theorem_1_41 n Ω

example : CoherentRing (holomorphicSheaf (⊤ : Opens (Fin 0 → ℂ))) :=
  theorem_1_41 0 ⊤

example : CoherentRing (holomorphicSheaf (⊥ : Opens (Fin 0 → ℂ))) :=
  theorem_1_41 0 ⊥

example {n : ℕ} (Ω : Opens (Fin n → ℂ)) (V : Opens Ω) :
    LocallyFinitelyGenerated
      (Relations (SheafOfModules.unit (holomorphicSheaf Ω))
        (U := V) (Fin.elim0 : Fin 0 → Coeff (holomorphicSheaf Ω) V)) :=
  theorem_1_41_relations Ω V _
