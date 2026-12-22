module

public import ANNS.ChapterIII.PerezJordanIndex
public import ANNS.ChapterIII.PerezCompactum

/-! # ANNS III.3.19. A bounded domain with Jordan boundary has no exterior hole -/

@[expose] public section
noncomputable section
open Set Function Metric

namespace ANNS.ChapterIII.Dynamics.Perez

variable {U L : Set ℂ} {x y : ℂ}

/-- Boundary of a component of an open plane set. -/
theorem component_frontier (ho : IsOpen U) :
    frontier (connectedComponentIn U x) ⊆ frontier U := by
  rw [ho.connectedComponentIn.frontier_eq,ho.frontier_eq]
  rintro z ⟨hz,hn⟩
  refine ⟨closure_mono (connectedComponentIn_subset U x) hz,fun ht => ?_⟩
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp hz _ ho.connectedComponentIn
    (mem_connectedComponentIn ht)
  apply hn
  rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
  exact mem_connectedComponentIn ht

/-- If an open domain is bounded and has Jordan boundary, every component
outside its closure is unbounded. Only this direction of separation is used.

For a supposed hole V, a point x in U and a point y in V, take a nontrivial
logarithmic relation between z-x and z-y on the Jordan curve. Applied to U
and V respectively, the interior index lemma forces both exponents to vanish. -/
theorem unbounded_exterior (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hn : U.Nonempty)
    (hj : ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ range γ = frontier U)
    (hy : y ∉ closure U) : ¬ Bornology.IsBounded (connectedComponentIn (closure U)ᶜ y) := by
  intro h
  let V := connectedComponentIn (closure U)ᶜ y
  have hv : y ∈ V := mem_connectedComponentIn hy
  have hV : IsOpen V := isClosed_closure.isOpen_compl.connectedComponentIn
  have hf : frontier V ⊆ frontier U := by
    have h' : frontier V ⊆ frontier (closure U)ᶜ :=
      component_frontier isClosed_closure.isOpen_compl
    rw [frontier_compl] at h'
    exact h'.trans frontier_closure_subset
  obtain ⟨x,hx⟩ := hn
  have hx' : x ∉ closure V := by
    have hs : V ⊆ Uᶜ := (connectedComponentIn_subset _ _).trans (compl_subset_compl.mpr subset_closure)
    exact fun hz => (closure_minimal hs ho.isClosed_compl hz) hx
  obtain ⟨γ,hc,hi,hr⟩ := hj
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)
  have hr' : range (γ ∘ e) = frontier U := by rw [e.surjective.range_comp,hr]
  have hxn : x ∉ range (γ ∘ e) := by rw [hr',ho.frontier_eq];exact fun h => h.2 hx
  have hyn : y ∉ range (γ ∘ e) := by rw [hr',ho.frontier_eq];exact fun h => hy h.1
  obtain ⟨a,b,H,hn',hH,hz⟩ := Jordan.relation (hc.comp e.continuous) (hi.comp e.injective) hxn hyn
  rw [hr'] at hz
  rcases hn' with ha|hb'
  · exact ha (Jordan.inner_index ho hb hx hy hH hz)
  · exact hb' (Jordan.inner_index (b := a) hV h hv hx' hH
      (fun z ht => (hz z (hf ht)).trans (mul_comm _ _)))

theorem Admissible.fill_subset {f : OpenPartialHomeomorph ℂ ℂ}
    (hu : Admissible f U) (hl : L ⊆ closure U) : fill L ⊆ closure U := by
  rintro z (hz | ⟨_, hb⟩)
  · exact hl hz
  by_contra hn
  exact unbounded_exterior hu.isOpen hu.bounded hu.connected.nonempty hu.jordan hn
    (hb.subset (connectedComponentIn_mono z (compl_subset_compl.mpr hl)))

end ANNS.ChapterIII.Dynamics.Perez
