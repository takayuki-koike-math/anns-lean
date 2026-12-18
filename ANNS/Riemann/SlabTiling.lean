module

public import ANNS.Riemann.Slab
public import ANNS.Riemann.PlanePieces

/-!
# A finite family of graph bands in one vertical slab

Two functions can represent the same graph on the slab, so the conclusions
about disjointness depend on the regions they define. A shared edge away
from the vertical ends lies in the interior of the union of the two tiles.
-/

@[expose] public section
noncomputable section

namespace ANNS.Riemann

open Set

variable {a b x : ℝ} {f g u v r s : ℝ → ℝ} {G : Set (ℝ → ℝ)}
  {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}

/-- The gap pairs whose open bands are contained in the given region. -/
def slabTiles (a b : ℝ) (G : Set (ℝ → ℝ)) (U : Set (ℝ × ℝ)) :
    Set ((ℝ → ℝ) × (ℝ → ℝ)) :=
  {q | SlabGap a b G q.1 q.2 ∧ openBand a b q.1 q.2 ⊆ U}

theorem slabTiles_finite (a b : ℝ) (U : Set (ℝ × ℝ)) (hG : G.Finite) :
    (slabTiles a b G U).Finite :=
  (SlabGap.finite hG a b).subset fun _ h => h.1

theorem slabTile_subset_closure (h : (f, g) ∈ slabTiles a b G U) : Band a b f g ⊆ closure U := by
  rw [← h.1.toIsGraphBand.closure_openBand]
  exact closure_mono h.2

/-- Vertical compactness gives a boundary value on either side. The nearest
graphs in the family then bound an open band that cannot cross the frontier. -/
theorem IsSlab.exists_slabTile (A : IsSlab a b G) (hG : G.Finite) (ho : IsOpen U)
    (hc : IsCompact (closure U))
    (hS : ∀ p ∈ frontier U, p.1 ∈ Ioo a b → ∃ f ∈ G, f p.1 = p.2)
    (hp : p ∈ U) (hx : p.1 ∈ Ioo a b) (hn : ∀ f ∈ G, f p.1 ≠ p.2) :
    ∃ f g, (f, g) ∈ slabTiles a b G U ∧ p ∈ openBand a b f g := by
  obtain ⟨l, u, hl, hu, hlU, huU⟩ :=
    exists_vertical_frontier ho hc (show (p.1, p.2) ∈ U from hp)
  obtain ⟨f, hf, hfl⟩ := hS _ hlU hx
  obtain ⟨g, hg, hgu⟩ := hS _ huU hx
  obtain ⟨r, s, hgap, hpr⟩ := A.exists_slabGap hG hx
    ⟨f, hf, hfl.trans_lt hl⟩ ⟨g, hg, hu.trans_eq hgu.symm⟩ hn
  have hi := hgap.toIsGraphBand.subset_interior_of_avoids_frontier
    (hgap.disjoint_frontier hS) ⟨p, hpr, hp⟩
  exact ⟨r, s, ⟨hgap, hi.trans interior_subset⟩, hpr⟩

/-- Equality at one interior parameter forces equality on the closed interval. -/
theorem IsSlab.eqOn_of_eq (A : IsSlab a b G) (hf : f ∈ G) (hg : g ∈ G)
    (hx : x ∈ Ioo a b) (he : f x = g x) : EqOn f g (Icc a b) :=
  fun {z} hz => le_antisymm (A.le hf hg hx he.le z hz) (A.le hg hf hx he.ge z hz)

namespace SlabGap

/-- Either one gap lies below the other throughout the slab, or the two
restrictions coincide on both sides. This does not compare extensions. -/
theorem trichotomy (h : SlabGap a b G f g) (k : SlabGap a b G u v) (A : IsSlab a b G) :
    (∀ t ∈ Icc a b, g t ≤ u t) ∨ (∀ t ∈ Icc a b, v t ≤ f t) ∨
      (EqOn f u (Icc a b) ∧ EqOn g v (Icc a b)) := by
  obtain ⟨z, haz, hzb⟩ := exists_between h.lt
  have hz : z ∈ Ioo a b := ⟨haz, hzb⟩
  rcases le_or_gt (g z) (u z) with hgu | hug
  · exact .inl (A.le h.upper_mem k.lower_mem hz hgu)
  rcases le_or_gt (v z) (f z) with hvf | hfv
  · exact .inr (.inl (A.le k.upper_mem h.lower_mem hz hvf))
  refine .inr (.inr ⟨A.eqOn_of_eq h.lower_mem k.lower_mem hz ?_,
    A.eqOn_of_eq h.upper_mem k.upper_mem hz ?_⟩)
  · exact le_antisymm
      (le_of_not_gt fun huf => k.gap z hz f h.lower_mem ⟨huf, hfv⟩)
      (le_of_not_gt fun hfu => h.gap z hz u k.lower_mem ⟨hfu, hug⟩)
  · exact le_antisymm
      (le_of_not_gt fun hvg => h.gap z hz v k.upper_mem ⟨hfv, hvg⟩)
      (le_of_not_gt fun hgv => k.gap z hz g h.upper_mem ⟨hug, hgv⟩)

private theorem ordered_of_ne (h : SlabGap a b G f g) (k : SlabGap a b G u v) (A : IsSlab a b G)
    (hne : openBand a b f g ≠ openBand a b u v) :
    (∀ t ∈ Icc a b, g t ≤ u t) ∨ (∀ t ∈ Icc a b, v t ≤ f t) := by
  rcases h.trichotomy k A with hgu | hvf | ⟨hfu, hgv⟩
  · exact .inl hgu
  · exact .inr hvf
  exfalso
  apply hne
  ext q
  change q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo (f q.1) (g q.1) ↔
    q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo (u q.1) (v q.1)
  apply and_congr_right
  intro hq
  rw [hfu (Ioo_subset_Icc_self hq), hgv (Ioo_subset_Icc_self hq)]

/-- The open part of a gap misses even the closed band of a different gap. -/
theorem disjoint_closed_of_ne (h : SlabGap a b G f g) (k : SlabGap a b G u v)
    (A : IsSlab a b G) (hne : openBand a b f g ≠ openBand a b u v) :
    Disjoint (openBand a b f g) (Band a b u v) := by
  apply disjoint_left.mpr
  intro q hq hq'
  rcases h.ordered_of_ne k A hne with hgu | hvf
  · exact hq.2.2.not_ge ((hgu _ hq'.1).trans hq'.2.1)
  · exact hq.2.1.not_ge (hq'.2.2.trans (hvf _ hq'.1))

theorem disjoint_of_ne (h : SlabGap a b G f g) (k : SlabGap a b G u v)
    (A : IsSlab a b G) (hne : openBand a b f g ≠ openBand a b u v) :
    Disjoint (openBand a b f g) (openBand a b u v) :=
  (h.disjoint_closed_of_ne k A hne).mono_right openBand_subset_band

/-- Ordered bands touching over an interior parameter share a whole side. -/
private theorem mem_interior_union_of_le (h : SlabGap a b G f g) (k : SlabGap a b G u v)
    (A : IsSlab a b G) (hle : ∀ t ∈ Icc a b, g t ≤ u t)
    (hp : p ∈ Band a b f g) (hp' : p ∈ Band a b u v) (hx : p.1 ∈ Ioo a b) :
    p ∈ interior (Band a b f g ∪ Band a b u v) := by
  have hmid : g p.1 = u p.1 := le_antisymm (hle _ hp.1) (hp'.2.1.trans hp.2.2)
  have he := A.eqOn_of_eq h.upper_mem k.lower_mem hx hmid
  have outer : IsGraphBand a b f v :=
    ⟨h.lt, h.lower, k.upper, fun t ht => (h.le t ht).trans ((hle t ht).trans (k.le t ht)),
      fun t ht => (h.strict t ht).trans ((hle t (Ioo_subset_Icc_self ht)).trans_lt (k.strict t ht))⟩
  have hi : openBand a b f v ⊆ Band a b f g ∪ Band a b u v := by
    intro q hq
    have hqx := Ioo_subset_Icc_self hq.1
    rcases le_total q.2 (g q.1) with hqg | hgq
    · exact .inl ⟨hqx, hq.2.1.le, hqg⟩
    · exact .inr ⟨hqx, (he hqx).ge.trans hgq, hq.2.2.le⟩
  have hpo : p ∈ openBand a b f v :=
    ⟨hx, (h.strict _ hx).trans_le (hmid.le.trans hp'.2.1),
       hp.2.2.trans_lt (hmid.le.trans_lt (k.strict _ hx))⟩
  exact interior_mono hi (mem_interior_iff_mem_nhds.mpr (outer.isOpen_openBand.mem_nhds hpo))

/-- Shared points away from the ends are interior points of the two-tile union. -/
theorem mem_interior_union (h : SlabGap a b G f g) (k : SlabGap a b G u v)
    (A : IsSlab a b G) (hne : openBand a b f g ≠ openBand a b u v)
    (hp : p ∈ Band a b f g) (hp' : p ∈ Band a b u v) (hx : p.1 ∈ Ioo a b) :
    p ∈ interior (Band a b f g ∪ Band a b u v) := by
  rcases h.ordered_of_ne k A hne with hgu | hvf
  · exact h.mem_interior_union_of_le k A hgu hp hp' hx
  · rw [union_comm]
    exact k.mem_interior_union_of_le h A hvf hp' hp hx

theorem eq_or_mem_interior_union (h : SlabGap a b G f g) (k : SlabGap a b G u v)
    (A : IsSlab a b G) (hp : p ∈ Band a b f g) (hp' : p ∈ Band a b u v)
    (hx : p.1 ∈ Ioo a b) :
    openBand a b f g = openBand a b u v ∨ p ∈ interior (Band a b f g ∪ Band a b u v) :=
  or_iff_not_imp_left.mpr fun hne => h.mem_interior_union k A hne hp hp' hx

/-- Three distinct open gaps cannot have a common point of their closures
except on one of the two vertical ends. -/
theorem endpoint_of_triple (h : SlabGap a b G f g) (k : SlabGap a b G u v)
    (l : SlabGap a b G r s) (A : IsSlab a b G)
    (hhk : openBand a b f g ≠ openBand a b u v)
    (hhl : openBand a b f g ≠ openBand a b r s)
    (hkl : openBand a b u v ≠ openBand a b r s)
    (hp : p ∈ Band a b f g) (hp' : p ∈ Band a b u v) (hp'' : p ∈ Band a b r s) :
    p.1 = a ∨ p.1 = b := by
  rcases hp.1.1.eq_or_lt with he | hax
  · exact .inl he.symm
  rcases hp.1.2.eq_or_lt with he | hxb
  · exact .inr he
  have hi := h.mem_interior_union k A hhk hp hp' ⟨hax, hxb⟩
  have hd : openBand a b r s ⊆ (interior (Band a b f g ∪ Band a b u v))ᶜ := by
    intro q hq hiq
    rcases interior_subset hiq with hq' | hq'
    · exact disjoint_left.mp (l.disjoint_closed_of_ne h A hhl.symm) hq hq'
    · exact disjoint_left.mp (l.disjoint_closed_of_ne k A hkl.symm) hq hq'
  have hcl := closure_minimal hd isOpen_interior.isClosed_compl
  rw [l.toIsGraphBand.closure_openBand] at hcl
  exact (hcl hp'' hi).elim

end SlabGap

end ANNS.Riemann
