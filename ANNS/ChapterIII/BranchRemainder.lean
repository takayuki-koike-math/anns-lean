module

public import ANNS.ChapterIII.BranchUniqueness
public import ANNS.ChapterIII.AnalyticGermClosure

/-! # ANNS III.2.45. Separate one branch from the finite union of all the others -/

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

theorem Component.remainder (hc : Component R x ⊤ P) (h : IsComplexSpace R) :
    ∃ Q : SetGerm R x, Analytic R x Q ∧ ¬ P ≤ Q ∧ P ⊔ Q = ⊤ := by
  have ht := analytic_top h x
  let s := components h ht
  have hp : P ∈ s := (mem_components h ht).mpr hc
  have ha : ∀ Q ∈ s.erase P, Analytic R x Q :=
    fun _ hq ↦ ((mem_components h ht).mp (Finset.mem_erase.mp hq).2).1.1
  refine ⟨(s.erase P).sup id,analytic_finite h _ ha,?_,?_⟩
  · intro e
    obtain ⟨Q,hq,he⟩ := member_of_cover hc.1 h _ ha e
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hq
    exact hn (le_antisymm (components_irredundant h ht P hp Q hm he) he)
  have he : (insert P (s.erase P)).sup id = ⊤ := by
    rw [Finset.insert_erase hp]
    exact decompose h ht
  simpa only [Finset.sup_insert,id_eq] using he

theorem Component.representatives (hc : Component R x ⊤ P) (h : IsComplexSpace R) :
    ∃ A B : Set R.space, setGerm R x A = P ∧ IsClosed A ∧ IsClosed B ∧
      Analytic R x (setGerm R x B) ∧ ¬ setGerm R x A ≤ setGerm R x B ∧ A ∪ B ∈ 𝓝 x := by
  obtain ⟨Q,hq,hn,he⟩ := hc.remainder h
  obtain ⟨A,ha,rfl⟩ := hc.1.1.closed_representative
  obtain ⟨B,hb,rfl⟩ := hq.closed_representative
  refine ⟨A,B,rfl,ha,hb,hq,hn,?_⟩
  have e : setGerm R x (Set.univ : Set R.space) ≤ setGerm R x (A ∪ B) := by
    rw [set_union,he]
    exact le_top
  exact (set_le.mp e).mono fun _ hz ↦ hz trivial

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
