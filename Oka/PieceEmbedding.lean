module

public import Oka.Polyhedra
public import Oka.OpenRestriction

/-! A stage of the exhaustion embeds as a relatively closed analytic subset of a finite-dimensional polydisc. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Piece
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable (P : Piece A) {Y Z : Opens P.D}


def map : TopCat.of P.outer ⟶ TopCat.of P.D :=
  TopCat.ofHom ⟨fun x => ⟨P.f x,x.property.2⟩,
    (P.continuous.comp continuous_subtypeVal).subtype_mk _⟩

theorem map_inj : Function.Injective P.map := by
  intro x y h
  exact Subtype.ext (P.inj x.property y.property (congrArg Subtype.val h))

theorem closed : IsClosedMap P.map := by
  intro S hs
  obtain ⟨T,ht,rfl⟩ := isClosed_induced_iff.mp hs
  have he : P.map '' ((Subtype.val : P.outer → X) ⁻¹' T) =
      (Subtype.val : P.D → P.V) ⁻¹' (P.f '' (P.B ∩ T)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,⟨P.to_B x.property,hx⟩,rfl⟩
    · rintro ⟨x,⟨hx,hxt⟩,hxy⟩
      have ho := (P.outer_iff x).mpr ⟨hx,hxy.symm ▸ y.property⟩
      exact ⟨⟨x,ho⟩,hxt,Subtype.ext hxy⟩
  rw [he]
  exact ((P.compact.inter_right ht).image P.continuous).isClosed.preimage continuous_subtypeVal

theorem embedding : Topology.IsClosedEmbedding P.map :=
  .of_continuous_injective_isClosedMap P.map.hom.continuous P.map_inj P.closed

theorem finiteOver : FiniteOver P.map where
  finite y := Set.Subsingleton.finite fun _ hx _ hz =>
    P.map_inj ((show P.map _ = y from hx).trans (show P.map _ = y from hz).symm)
  closed p U hU := by
    have hc := P.closed _ U.isOpen.isClosed_compl
    refine ⟨⟨_,hc.isOpen_compl⟩,?_,?_⟩
    · rintro ⟨x,hx,ex⟩
      exact hx (hU ⟨x,ex⟩)
    · intro x hx
      by_contra hn
      exact hx ⟨x,hn,rfl⟩

abbrev Zset := P.f '' (P.outer : Set X)

/-- Shrink near a fibre, including an empty fibre. -/
theorem near {z : P.V} (hz : z ∈ P.D) {C : X → Prop}
    (h : ∀ x ∈ P.outer, P.f x = z → ∀ᶠ y in 𝓝 x, C y) :
    ∀ᶠ w in 𝓝 z, ∀ x ∈ P.outer, P.f x = w → C x := by
  let K := P.B \ interior {x | C x}
  have hc : IsClosed (P.f '' K) := ((P.compact.diff isOpen_interior).image P.continuous).isClosed
  have he : z ∉ P.f '' K := by
    rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact hx' (mem_interior_iff_mem_nhds.mpr (h x ((P.outer_iff x).mpr ⟨hx,hz⟩) rfl))
  filter_upwards [hc.isOpen_compl.mem_nhds he] with w hw x hx hfx
  by_contra h'
  exact hw ⟨x,⟨P.to_B hx,fun hu => h' (interior_subset hu)⟩,hfx⟩

theorem analytic (z : P.V) (hz : z ∈ P.D) : Second.AnalyticSetAt P.Zset z := by
  by_cases h : z ∈ P.Zset
  · obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨U,hu,hU⟩ := P.cover _ hx
    obtain ⟨n,g,hg,he⟩ := hU.image (P.outer ⊓ U) inf_le_right x ⟨hx,hu⟩
    refine ⟨n,g,hg,?_⟩
    have h' := P.near hz (C := fun y => y ∈ U) (by
      intro y hy he
      rw [P.inj hy hx he]
      exact U.isOpen.mem_nhds hu)
    filter_upwards [he,h'] with w hw hw'
    rw [← hw]
    exact ⟨by rintro ⟨y,hy,ey⟩; exact ⟨y,⟨hy,hw' y hy ey⟩,ey⟩,
      by rintro ⟨y,hy,ey⟩; exact ⟨y,hy.1,ey⟩⟩
  · refine ⟨1,fun _ _ => 1,fun _ => analyticAt_const,?_⟩
    have h' := P.near hz (C := fun _ => False) (fun x hx ex => (h ⟨x,hx,ex⟩).elim)
    filter_upwards [h'] with w hw
    exact ⟨by rintro ⟨x,hx,ex⟩; exact (hw x hx ex).elim,fun e => (one_ne_zero (e 0)).elim⟩

abbrev dom (Y : Opens P.D) := Open.up P.outer (pre P.map Y)

theorem dom_le (Y : Opens P.D) : P.dom Y ≤ P.outer := Open.up_le _
theorem dom_mono (i : Y ≤ Z) : P.dom Y ≤ P.dom Z :=
  Open.up_mono _ (pre_le _ i)
theorem dom_top : P.outer ≤ P.dom ⊤ := Open.up_top _

theorem mem {x : X} (Y : Opens P.D) :
    x ∈ P.dom Y ↔ x ∈ P.outer ∧ P.f x ∈ region Y := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.property,mem_region.mpr (show P.map a ∈ Y from ha)⟩
  · exact fun h => ⟨⟨x,h.1⟩,(mem_region (U := Y) (x := P.map ⟨x,h.1⟩)).mp h.2,rfl⟩

theorem compact_core : IsCompact {x | x ∈ P.outer ∧ P.f x ∈ P.K} := by
  have he : {x | x ∈ P.outer ∧ P.f x ∈ P.K} = P.B ∩ P.f ⁻¹' P.K := by
    ext x
    exact ⟨fun h => ⟨P.to_B h.1,h.2⟩,fun h => ⟨(P.outer_iff x).mpr ⟨h.1,P.room' h.2⟩,h.2⟩⟩
  rw [he]
  exact P.compact.inter_right (P.brick.compact.isClosed.preimage P.continuous)

end Oka.Stein.Piece
