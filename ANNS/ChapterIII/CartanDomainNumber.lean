module

public import ANNS.ChapterIII.CartanDomain

/-! # ANNS III.2.162, pp.504–505. Finite global generation on stalks and
vanishing of the actual right-derived section functors. The pseudoconvexity
criterion used here is holomorphic convexity as recalled in §2.10. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan

open Coherence ANNS.ChapterII Set
variable {n : ℕ} {Ω : Opens (Fin n → ℂ)}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}


/-- III.2.162 (A) and (B), in terms of the ANNS definitions. -/
theorem theorem_2_162 (a : DomainConvex Ω) (h : Coherent M) :
    GlobalGeneration M ∧ PositiveVanishing M :=
  domain a h

theorem theorem_2_162_A (a : DomainConvex Ω) (h : Coherent M) (x : Ω) :
    ∃ (k : ℕ) (s : Fin k → Sec M ⊤),
      Submodule.span (ringAt (holomorphicSheaf Ω) x)
        (Set.range fun j ↦ germ M (x := x) (U := ⊤) trivial (s j)) = ⊤ :=
  (theorem_2_162 a h).1 x

theorem theorem_2_162_B (a : DomainConvex Ω) (h : Coherent M)
    (q : ℕ) (e : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of Ω) (holomorphicSheaf Ω) ⊤ q).obj M) :=
  (theorem_2_162 a h).2 q e

end ANNS.ChapterIII.Cartan
