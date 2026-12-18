module

public import ANNS.ChapterIII.BranchDecomposition

/-! # ANNS III.2.39. Uniqueness of the finite irredundant decomposition, including empty germs -/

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

def Irredundant (s : Finset (SetGerm R x)) : Prop :=
  ∀ Q ∈ s, ∀ Z ∈ s, Q ≤ Z → Z ≤ Q

theorem components_irredundant (h : IsComplexSpace R) (hp : Analytic R x P) :
    Irredundant (components h hp) := by
  intro Q hQ Z hZ hle
  have hq := (mem_components h hp).mp hQ
  have hz := (mem_components h hp).mp hZ
  exact hq.2.2 Z hz.1 hz.2.1 hle

theorem exists_component (h : IsComplexSpace R) (hp : Analytic R x P)
    (hq : Irreducible R x Q) (he : Q ≤ P) :
    ∃ Z ∈ components h hp, Q ≤ Z :=
  member_of_cover hq h _ (fun _ hZ ↦ ((mem_components h hp).mp hZ).1.1)
    (he.trans_eq (decompose h hp).symm)

theorem necessary (h : IsComplexSpace R) (hp : Analytic R x P)
    {s : Finset (SetGerm R x)} (hs : ∀ Q ∈ s, Irreducible R x Q)
    (e : s.sup id = P) : components h hp ⊆ s := by
  intro Q hQ
  have hq := (mem_components h hp).mp hQ
  obtain ⟨Z,hZ,hQZ⟩ := member_of_cover hq.1 h s (fun _ hz ↦ (hs _ hz).1)
    (hq.2.1.trans_eq e.symm)
  have hZP : Z ≤ P := (Finset.le_sup (f := id) hZ).trans_eq e
  exact (le_antisymm (hq.2.2 Z (hs Z hZ) hZP hQZ) hQZ) ▸ hZ

theorem uniqueness (h : IsComplexSpace R) (hp : Analytic R x P)
    {s : Finset (SetGerm R x)} (hs : ∀ Q ∈ s, Irreducible R x Q)
    (e : s.sup id = P) (hi : Irredundant s) : s = components h hp := by
  refine Finset.Subset.antisymm ?_ (necessary h hp hs e)
  intro Q hQ
  obtain ⟨Z,hZ,hQZ⟩ := exists_component h hp (hs Q hQ)
    ((Finset.le_sup (f := id) hQ).trans_eq e)
  have he : Z = Q := le_antisymm (hi Q hQ Z (necessary h hp hs e hZ) hQZ) hQZ
  exact he ▸ hZ

theorem local_decomposition (h : IsComplexSpace R) (hp : Analytic R x P) :
    ∃! s : Finset (SetGerm R x), s.sup id = P ∧
      (∀ Q ∈ s, Irreducible R x Q) ∧ Irredundant s :=
  ⟨components h hp,
    ⟨decompose h hp,fun _ hQ ↦ ((mem_components h hp).mp hQ).1,components_irredundant h hp⟩,
    fun _ hs ↦ uniqueness h hp hs.2.1 hs.1 hs.2.2⟩

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
