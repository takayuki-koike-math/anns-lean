module

public import ANNS.ChapterIII.PerezJordanExterior
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # ANNS III.3.19. Filling the bounded complementary components of a continuum -/

@[expose] public section
noncomputable section

open Set Function Metric

namespace ANNS.ChapterIII.Dynamics.Perez

variable {L : Set ℂ} {x y : ℂ}

theorem subset_fill : L ⊆ fill L := subset_union_left

theorem outside_fill_iff :
    x ∈ (fill L)ᶜ ↔ x ∈ Lᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Lᶜ x) := by
  change (¬ (x ∈ L ∨ x ∈ Lᶜ ∧ _)) ↔ _
  exact ⟨fun h => ⟨fun e => h (.inl e), fun hb => h (.inr ⟨fun e => h (.inl e), hb⟩)⟩,
    fun ⟨hx,hb⟩ h => h.elim hx (fun e => hb e.2)⟩

theorem outside_component (hx : x ∈ (fill L)ᶜ) :
    connectedComponentIn Lᶜ x ⊆ (fill L)ᶜ := by
  intro z hz
  refine outside_fill_iff.mpr ⟨connectedComponentIn_subset _ _ hz, ?_⟩
  rw [← connectedComponentIn_eq hz]
  exact (outside_fill_iff.mp hx).2

theorem fill_closed (hl : IsClosed L) : IsClosed (fill L) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  exact ⟨_,outside_component hx,hl.isOpen_compl.connectedComponentIn,
    mem_connectedComponentIn (outside_fill_iff.mp hx).1⟩

theorem hole_boundary (hl : IsClosed L) :
    frontier (connectedComponentIn Lᶜ x) ⊆ L := by
  have h := component_frontier (x := x) hl.isOpen_compl
  rw [frontier_compl] at h
  exact h.trans hl.frontier_subset

theorem fill_connected (hl : IsClosed L) (hc : IsConnected L) : IsConnected (fill L) := by
  obtain ⟨x,hx⟩ := hc.nonempty
  refine ⟨⟨x,subset_fill hx⟩,isPreconnected_of_forall x ?_⟩
  rintro y (hy | ⟨hy,hb⟩)
  · exact ⟨L,subset_fill,hx,hy,hc.isPreconnected⟩
  let D := connectedComponentIn Lᶜ y
  have hD : y ∈ D := mem_connectedComponentIn hy
  have hs : D ⊆ fill L := by
    intro z hz
    refine Or.inr ⟨connectedComponentIn_subset _ _ hz, ?_⟩
    rwa [← connectedComponentIn_eq hz]
  have hn : D ≠ univ := fun h => (show x ∈ Lᶜ from connectedComponentIn_subset Lᶜ y
    (show x ∈ D by rw [h]; exact mem_univ _)) hx
  obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr ⟨⟨y,hD⟩,hn⟩
  exact ⟨L ∪ closure D, union_subset subset_fill (closure_minimal hs (fill_closed hl)),
    Or.inl hx, Or.inr (subset_closure hD),
    IsPreconnected.union z (hole_boundary hl hz) hz.1 hc.isPreconnected
      isPreconnected_connectedComponentIn.closure⟩

theorem crosses_sphere {D : Set ℂ} (hd : IsPreconnected D)
    (hu : ¬ Bornology.IsBounded D) {r : ℝ} (hx : x ∈ D) (hr : x ∈ ball (0 : ℂ) r) :
    ∃ z ∈ D, z ∈ sphere (0 : ℂ) r := by
  have hn : ¬ D ⊆ ball (0 : ℂ) r := fun h => hu (isBounded_ball.subset h)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
  have hf : Continuous fun z : ℂ => dist z 0 := continuous_id.dist continuous_const
  obtain ⟨z,hz,h⟩ := hd.intermediate_value₂ hx hy hf.continuousOn continuousOn_const
    (mem_ball.mp hr).le (le_of_not_gt (fun e => hy' (mem_ball.mpr e)))
  exact ⟨z,hz,mem_sphere.mpr h⟩

/-- The unbounded exterior component is unique. We only need connectedness
of a round circle and the intermediate value property on each component. -/
theorem common_exterior (hb : Bornology.IsBounded L) (hx : x ∈ (fill L)ᶜ)
    (hy : y ∈ (fill L)ᶜ) : connectedComponentIn Lᶜ x = connectedComponentIn Lᶜ y := by
  obtain ⟨r,h⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp ((hb.insert x).insert y)
  obtain ⟨z,hz,hz'⟩ := crosses_sphere isPreconnected_connectedComponentIn
    (outside_fill_iff.mp hx).2 (mem_connectedComponentIn (outside_fill_iff.mp hx).1)
    (h (by simp))
  obtain ⟨w,hw,hw'⟩ := crosses_sphere isPreconnected_connectedComponentIn
    (outside_fill_iff.mp hy).2 (mem_connectedComponentIn (outside_fill_iff.mp hy).1)
    (h (by simp))
  have hs : sphere (0 : ℂ) r ⊆ Lᶜ := fun a ha hL => by
    have hh := mem_ball.mp (h (Or.inr (Or.inr hL)))
    exact (ne_of_lt hh) (mem_sphere.mp ha)
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have h' := (isPreconnected_sphere hd 0 r).subset_connectedComponentIn hz' hs hw'
  exact (connectedComponentIn_eq hz).trans
    ((connectedComponentIn_eq h').trans (connectedComponentIn_eq hw).symm)

theorem fill_full (hk : IsCompact (fill L)) : Full (fill L) := by
  refine ⟨nonempty_compl.mpr hk.ne_univ,isPreconnected_of_forall_pair ?_⟩
  intro x hx y hy
  have h := common_exterior (hk.isBounded.subset subset_fill) hx hy
  refine ⟨_,outside_component hx,mem_connectedComponentIn (outside_fill_iff.mp hx).1,?_,
    isPreconnected_connectedComponentIn⟩
  rw [h]
  exact mem_connectedComponentIn (outside_fill_iff.mp hy).1

end ANNS.ChapterIII.Dynamics.Perez
