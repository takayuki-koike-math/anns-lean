import ANNS.ChapterIII.OkaCartanSpaces

/- Both parts explicitly in the notation of ANNS. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

variable {R : LocRingSpC} {M : SheafOfModules.{0} (structureSheaf R)}
variable (c : IsComplexSpace R) (p : SteinSpace R) (h : Coherent M)

include c p in
example : Oka.Stein.IsStein (ThickModel.functions c) :=
  (stein_iff_oka c).mp p

include c p in
example (K : Set R.space) (k : IsCompact K) :
    IsCompact {x : R.space | ∀ s : Sections R.space ⊤,
      normValue (R := R) s x ≤ sSup (normValue (R := R) s '' K)} :=
  ((definition_2_157 c).mp p).1 K k

include c p h

example (x : R.space) :
    ∃ (k : ℕ) (s : Fin k → Sec M ⊤), Submodule.span (ringAt (structureSheaf R) x)
      (Set.range fun j ↦ germ M (x := x) (U := ⊤) trivial (s j)) = ⊤ :=
  theorem_2_165_A c p h x

example (q : ℕ) (e : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M) :=
  theorem_2_165_B c p h q e

example (K : Set R.space) (k : IsCompact K) :
    ∃ (r : ℕ) (s : Fin r → Sec M ⊤) (U : Opens R.space), K ⊆ U ∧
      Spans M (fun j ↦ Oka.Transfer.rst M (le_top (a := U)) (s j)) :=
  cartan_compact c p h K k
