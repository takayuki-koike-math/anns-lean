import ANNS
import ANNS.ChapterIII

open ANNS.ChapterIII ANNS.ChapterIII.Coherence TopologicalSpace

#check ANNS.ChapterII.SheafModules.kernelStalkIso
#check ANNS.ChapterIII.theorem_1_18_one_variable
#check ANNS.ChapterIII.definition_1_36
#check ANNS.ChapterIII.theorem_1_41

example (Ω : Opens (Fin 0 → ℂ)) : CoherentRing (holomorphicSheaf Ω) :=
  theorem_1_41_zero Ω
