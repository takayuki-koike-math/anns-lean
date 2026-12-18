module

public import ANNS.ChapterIII.LocalBranch

/-! # ANNS III.2.39. The canonical finite union of irreducible germs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

theorem analytic_finite (h : IsComplexSpace R) (s : Finset (SetGerm R x))
    (hs : ∀ Q ∈ s, Analytic R x Q) : Analytic R x (s.sup id) := by
  induction s using Finset.induction_on with
  | empty => simpa using analytic_bot h x
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    exact (hs a (Finset.mem_insert_self _ _)).sup
      (ih fun Q hQ ↦ hs Q (Finset.mem_insert_of_mem hQ))

theorem member_of_cover (hp : Irreducible R x P) (h : IsComplexSpace R)
    (s : Finset (SetGerm R x)) (hs : ∀ Q ∈ s, Analytic R x Q) (e : P ≤ s.sup id) :
    ∃ Q ∈ s, P ≤ Q := by
  induction s using Finset.induction_on with
  | empty => exact (hp.2.1 (bot_unique (by simpa using e))).elim
  | @insert a s ha ih =>
    have ht : ∀ Q ∈ s, Analytic R x Q := fun Q hQ ↦ hs Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.sup_insert] at e
    rcases hp.cover h (hs a (Finset.mem_insert_self _ _)) (analytic_finite h s ht) e with he | he
    · exact ⟨a,Finset.mem_insert_self _ _,he⟩
    obtain ⟨Q,hQ,hPQ⟩ := ih ht he
    exact ⟨Q,Finset.mem_insert_of_mem hQ,hPQ⟩

def components (h : IsComplexSpace R) (hp : Analytic R x P) : Finset (SetGerm R x) :=
  (finite_components h hp).toFinset

theorem mem_components (h : IsComplexSpace R) (hp : Analytic R x P) :
    Q ∈ components h hp ↔ Component R x P Q :=
  Set.Finite.mem_toFinset _

theorem decompose (h : IsComplexSpace R) (hp : Analytic R x P) :
    (components h hp).sup id = P := by
  have hs := fun Q (hq : Q ∈ components h hp) ↦ (mem_components h hp).mp hq
  refine le_antisymm (Finset.sup_le fun Q hq ↦ (hs Q hq).2.1) ?_
  rw [reverse h (analytic_finite h _ fun Q hq ↦ (hs Q hq).1.1)]
  have eh : sInf (germIdeal R x P).minimalPrimes = germIdeal R x P :=
    Ideal.sInf_minimalPrimes.trans (germ_radical P).radical
  refine le_trans ?_ eh.le
  refine le_sInf fun I hI ↦ ?_
  have he : zeroGerm h I ∈ components h hp :=
    (mem_components h hp).mpr (minimal_component h hp hI)
  exact (germ_antitone _ (Finset.le_sup (f := id) he)).trans_eq
    ((theorem_2_37 h I).trans hI.1.1.radical)

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
