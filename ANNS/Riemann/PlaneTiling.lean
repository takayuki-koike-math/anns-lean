module

public import ANNS.Riemann.DrawingCuts
public import ANNS.Riemann.PlaneDensity
public import ANNS.Riemann.SlabTiling
public import ANNS.Riemann.BandDisc

/-!
# A finite tiling of a plane region by disc domains

A finite drawing containing the frontier determines vertical cuts. On each
slab, take the open gaps lying in the region. Away from the drawing and the
cut lines these gaps already cover the region. Density and finiteness then
give an exact cover of its closure by their closed discs.
-/

@[expose] public section
noncomputable section

namespace ANNS.Riemann.Drawing

open Set

variable {S U V W : Set (ℝ × ℝ)} (d : Drawing S)

/-- Open bands of all adjacent active graph pairs contained in `U`.
The tiles are sets, independent of duplicate graph representations. -/
def tiles (U : Set (ℝ × ℝ)) : Set (Set (ℝ × ℝ)) :=
  ⋃ i ∈ {i : ℝ × ℝ | Consecutive d.cuts i.1 i.2},
    (fun q : (ℝ → ℝ) × (ℝ → ℝ) => openBand i.1 i.2 q.1 q.2) ''
      slabTiles i.1 i.2 (d.active i.1 i.2) U

theorem mem_tiles_iff : V ∈ d.tiles U ↔
    ∃ a b f g, Consecutive d.cuts a b ∧
      (f, g) ∈ slabTiles a b (d.active a b) U ∧ V = openBand a b f g := by
  constructor
  · intro hV
    obtain ⟨⟨a, b⟩, hab, ⟨f, g⟩, hfg, he⟩ := mem_iUnion₂.mp hV
    exact ⟨a, b, f, g, hab, hfg, he.symm⟩
  · rintro ⟨a, b, f, g, hab, hfg, rfl⟩
    exact mem_iUnion₂.mpr ⟨(a, b), hab, (f, g), hfg, rfl⟩

theorem finite_tiles (U : Set (ℝ × ℝ)) : (d.tiles U).Finite :=
  (Consecutive.finite d.finite_cuts).biUnion fun i _ =>
    (slabTiles_finite i.1 i.2 U (d.finite_active i.1 i.2)).image _

theorem tile_disc_domain (hV : V ∈ d.tiles U) : IsDiscDomain V := by
  obtain ⟨a, b, f, g, _, hfg, rfl⟩ := d.mem_tiles_iff.mp hV
  exact hfg.1.toIsGraphBand.disc_domain

theorem tile_subset (hV : V ∈ d.tiles U) : V ⊆ U := by
  obtain ⟨a, b, f, g, _, hfg, rfl⟩ := d.mem_tiles_iff.mp hV
  exact hfg.2

/-- In one slab distinct gaps are disjoint. In different slabs even their
open horizontal projections are disjoint. -/
theorem tiles_disjoint (hV : V ∈ d.tiles U) (hW : W ∈ d.tiles U) (hne : V ≠ W) :
    Disjoint V W := by
  obtain ⟨a, b, f, g, hab, hfg, rfl⟩ := d.mem_tiles_iff.mp hV
  obtain ⟨u, v, r, s, huv, hrs, rfl⟩ := d.mem_tiles_iff.mp hW
  by_cases he : (a, b) = (u, v)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hfg.1.disjoint_of_ne hrs.1 (d.active_slab (Subset.refl _) hab) hne
  apply disjoint_left.mpr
  intro p hp hq
  rcases hab.ordered huv he with hbu | hva
  · exact hp.1.2.not_ge (hbu.trans hq.1.1.le)
  · exact hq.1.2.not_ge (hva.trans hp.1.1.le)

/-- An unmarked point off the drawing lies in a tile. A vertical boundary
point supplies the slab containing its abscissa. -/
theorem exists_tile_of_avoids (ho : IsOpen U) (hc : IsCompact (closure U))
    (hf : frontier U ⊆ S) {p : ℝ × ℝ} (hp : p ∈ U) (hx : p.1 ∉ d.cuts) (hn : p ∉ S) :
    ∃ V ∈ d.tiles U, p ∈ V := by
  obtain ⟨l, _, _, _, hl, _⟩ :=
    exists_vertical_frontier ho hc (show (p.1, p.2) ∈ U from hp)
  obtain ⟨a, b, hab, hpx⟩ :=
    d.exists_consecutive (Subset.refl _) d.finite_cuts (hf hl) hx
  have hfront : ∀ q ∈ frontier U, q.1 ∈ Ioo a b → ∃ f ∈ d.active a b, f q.1 = q.2 :=
    fun q hq hqx => (d.mem_iff_active (Subset.refl _) hab hqx q.2).mp (hf hq)
  have havoid : ∀ f ∈ d.active a b, f p.1 ≠ p.2 :=
    fun f hfn he => hn ((d.mem_iff_active (Subset.refl _) hab hpx p.2).mpr ⟨f, hfn, he⟩)
  obtain ⟨f, g, hfg, hm⟩ := (d.active_slab (Subset.refl _) hab).exists_slabTile
    (d.finite_active a b) ho hc hfront hp hpx havoid
  exact ⟨openBand a b f g, d.mem_tiles_iff.mpr ⟨a, b, f, g, hab, hfg, rfl⟩, hm⟩

theorem union_closure_tiles (ho : IsOpen U) (hc : IsCompact (closure U))
    (hf : frontier U ⊆ S) :
    (⋃ V ∈ d.tiles U, closure V) = closure U := by
  apply Subset.antisymm
  · exact iUnion₂_subset fun _ hV => closure_mono (d.tile_subset hV)
  · refine d.closure_subset_of_cover ho d.cuts d.finite_cuts
      ((d.finite_tiles U).isClosed_biUnion fun _ _ => isClosed_closure) ?_
    intro p hp hx hn
    obtain ⟨V, hV, hpV⟩ := d.exists_tile_of_avoids ho hc hf hp hx hn
    exact mem_iUnion₂.mpr ⟨V, hV, subset_closure hpV⟩

include d in
/-- The region admits finitely many disjoint open disc domains with closures
covering the entire closed region, including the drawing and cut lines. -/
theorem exists_plane_tiling (ho : IsOpen U) (hc : IsCompact (closure U))
    (hf : frontier U ⊆ S) :
    ∃ B : Set (Set (ℝ × ℝ)), B.Finite ∧ (∀ V ∈ B, IsDiscDomain V ∧ V ⊆ U) ∧
      (∀ V ∈ B, ∀ W ∈ B, V ≠ W → Disjoint V W) ∧ (⋃ V ∈ B, closure V) = closure U :=
  ⟨d.tiles U, d.finite_tiles U, fun _ hV => ⟨d.tile_disc_domain hV, d.tile_subset hV⟩,
    fun _ hV _ hW => d.tiles_disjoint hV hW, d.union_closure_tiles ho hc hf⟩

end ANNS.Riemann.Drawing
