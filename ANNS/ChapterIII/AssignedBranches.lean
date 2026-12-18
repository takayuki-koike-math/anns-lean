module

public import ANNS.ChapterIII.RegularComponents

/-! # ANNS III.2.45. The closure of a regular component is locally the union of its assigned branches -/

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

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

open Branches

def assigned (h : IsComplexSpace R) (x p : R.space) :=
  (Branches.components h (analytic_top h x)).filter (· ≤ setGerm R x (closure (part R p)))

theorem assigned_eq (h : IsComplexSpace R) (x p : R.space) :
    setGerm R x (closure (part R p)) = (assigned h x p).sup id := by
  let G := part R p
  let s := assigned h x p
  have ha : Branches.Analytic R x (s.sup id) := analytic_finite h s fun _ hq ↦
    ((mem_components h (analytic_top h x)).mp (Finset.mem_filter.mp hq).1).1.1
  obtain ⟨A,ho,he⟩ := ha.closed_representative
  have hu : (⊤ : SetGerm R x) ≤ setGerm R x (A ∪ Gᶜ) := by
    have ht := analytic_top h x
    conv_lhs => rw [← decompose h ht]
    apply Finset.sup_le
    intro Q hq
    obtain ⟨C,hc,_,hr,_,_,hc'⟩ := branch_piece h ((mem_components h ht).mp hq) univ_mem
    by_cases hx : (C ∩ G).Nonempty
    · have hle : Q ≤ setGerm R x (closure G) := hc'.ge.trans (set_le.mpr
        (Eventually.of_forall fun _ hz ↦ closure_mono (assign hr hc.isPreconnected hx) hz))
      rw [set_union,he]
      exact le_sup_of_le_left (Finset.le_sup (f := id) (s := s) (Finset.mem_filter.mpr ⟨hq,hle⟩))
    have hs : C ⊆ Gᶜ := fun z hz hz' ↦ hx ⟨z,hz,hz'⟩
    have hcl := closure_minimal hs (part_open h p).isClosed_compl
    rw [set_union]
    exact le_sup_of_le_right (hc'.ge.trans (set_le.mpr (Eventually.of_forall fun _ ↦ @hcl _)))
  have hg : setGerm R x G ≤ setGerm R x A := set_le.mpr
    (((set_le (R := R) (A := univ)).mp hu).mono fun z hz hG ↦
      (hz trivial).resolve_right (not_not.mpr hG))
  refine le_antisymm ?_ (Finset.sup_le fun _ hq ↦ (Finset.mem_filter.mp hq).2)
  have he' := Branches.closure_le hg
  rw [ho.closure_eq,he] at he'
  exact he'

theorem analytic_closure (h : IsComplexSpace R) (p : R.space) :
    AnalyticSubset R (closure (part R p)) := by
  apply analytic_all.mpr
  intro x
  rw [assigned_eq h x p]
  exact analytic_finite h _ fun _ hq ↦
    ((mem_components h (analytic_top h x)).mp (Finset.mem_filter.mp hq).1).1.1

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
