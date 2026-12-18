module

public import ANNS.ChapterIII.UnramifiedProjection
public import ANNS.ChapterIII.PrimeSeparation

/-! # ANNS III.2.43. Every nonempty clopen part of the regular covering meets fibres arbitrarily near the centre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

namespace ProjectionData

variable {U D : Set B} (P : ProjectionData π Z U d)

variable {G H : Set V}

include P in
theorem full_image (hc : IsPreconnected (away U d)) (hg : IsOpen G) (hh : IsOpen H)
    (he : ∀ z ∈ overSet π Z (away U d), z ∈ G ↔ z ∉ H)
    (hne : (overSet π Z (away U d) ∩ G).Nonempty) :
    ∀ y ∈ away U d, ∃ z ∈ Points π Z y, z ∈ G := by
  let : PreconnectedSpace (away U d) := Subtype.preconnectedSpace hc
  let E := overSet π Z (away U d)
  let T := (Subtype.val : E → V) ⁻¹' G
  have hto : IsOpen T := hg.preimage continuous_subtypeVal
  have htc : IsClosed T := by
    have ht : T = (Subtype.val : E → V) ⁻¹' Hᶜ := Set.ext fun z ↦ he _ z.property
    rw [ht]
    exact hh.isClosed_compl.preimage continuous_subtypeVal
  have hc' : IsClosedMap (onBase π Z (away U d)) :=
    closed_projection fun _ hp ↦ P.finite _ hp.1
  have hi : IsClopen (onBase π Z (away U d) '' T) :=
    ⟨hc' _ htc,P.cover.isLocalHomeomorph.isOpenMap _ hto⟩
  obtain ⟨x,hxe,hxg⟩ := hne
  have hall := hi.eq_univ ⟨_,⟨x,hxe⟩,hxg,rfl⟩
  intro y hy
  obtain ⟨z,hz,hz'⟩ := (Set.ext_iff.mp hall ⟨y,hy⟩).mpr trivial
  exact ⟨z.val,⟨z.property.1,congrArg Subtype.val hz'⟩,hz⟩

include P in
theorem side_near (hc : IsPreconnected (away U d)) (hf : ∃ᶠ y in 𝓝 0, y ∈ away U d)
    (hs : Concentrated π Z 0 a) (hg : IsOpen G) (hh : IsOpen H)
    (he : ∀ z ∈ overSet π Z (away U d), z ∈ G ↔ z ∉ H)
    (hne : (overSet π Z (away U d) ∩ G).Nonempty) :
    ¬ ∀ᶠ z in 𝓝 a, z ∈ patch π Z d → z ∉ G := by
  intro hn
  obtain ⟨y,hy,hf'⟩ := (hf.and_eventually (hs hn)).exists
  obtain ⟨z,hz,hg'⟩ := P.full_image hc hg hh he hne y hy
  exact hf' z hz ⟨hz.1,by rw [hz.2]; exact hy.2⟩ hg'

end ProjectionData

end ANNS.ChapterIII.Parametrization
