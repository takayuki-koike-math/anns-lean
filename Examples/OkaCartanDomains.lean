import ANNS.ChapterIII.OkaCartanDomains

/- ANNS III.2.162 in the notation of III.1.41 and II.3.61. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII

variable {n : ℕ} {Ω : Opens (Fin n → ℂ)}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
variable (p : Cartan.DomainConvex Ω) (h : Coherent M)
include p h

example (x : Ω) :
    ∃ (k : ℕ) (s : Fin k → Sec M ⊤), Submodule.span (ringAt (holomorphicSheaf Ω) x)
      (Set.range fun j ↦ germ M (x := x) (U := ⊤) trivial (s j)) = ⊤ :=
  Cartan.theorem_2_162_A p h x

example (q : ℕ) (e : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of Ω) (holomorphicSheaf Ω) ⊤ q).obj M) :=
  Cartan.theorem_2_162_B p h q e

example : Cartan.CompactGeneration M := Cartan.domain_compact p h
