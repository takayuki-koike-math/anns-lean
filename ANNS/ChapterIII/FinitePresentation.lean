module

public import ANNS.ChapterIII.ProjectionRestriction

/-! # ANNS III.2.43. A finite representative with exceptional equation and a uniform sheet count -/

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

open TopologicalSpace

/-- This uses the actual cut-down subset as source. The exceptional set is
the vanishing locus of a single analytic function on the base. -/
structure Parametrized (π : V → B) (Z : Set V) (U : Set B) (d : B → ℂ) (q : ℕ) : Prop where
  data : ProjectionData π Z U d
  maps : MapsTo π Z U
  central : Points π Z 0 = {0}
  proper_exception : (away U d).Nonempty
  connected : IsConnected (overSet π Z (away U d))
  positive : 1 ≤ q
  degree : ∀ p ∈ away U d, (Points π Z p).ncard = q
  bound : ∀ p ∈ U, (Points π Z p).ncard ≤ q

variable {U : Set B} {q : ℕ}

theorem Parametrized.finite (h : Parametrized π Z U d q) :
    FiniteHolomorphic π Z (⟨U,h.data.base⟩ : Opens B) := by
  have he := h.data.toFinite
  rwa [overSet_eq h.maps] at he

theorem Parametrized.surjective (h : Parametrized π Z U d q) :
    Function.Surjective (fun z : Z ↦ (⟨π z,h.maps z.property⟩ : U)) := by
  intro p
  obtain ⟨x,hx,e⟩ := h.data.onto p.property
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

theorem Parametrized.dense (h : Parametrized π Z U d q) :
    Z ⊆ closure (overSet π Z (away U d)) := by
  have he := h.data.dense_source
  rwa [overSet_eq h.maps] at he

theorem Parametrized.connected_all (h : Parametrized π Z U d q) : IsConnected Z :=
  h.connected.subset_closure (fun _ hz ↦ hz.1) h.dense

theorem central_singleton (h : Dominant π Z a) : Points π Z 0 = {a} := by
  ext z
  constructor
  · intro hz
    change z = a
    by_contra hn
    exact (h.small (isClosed_singleton.isOpen_compl.eventually_mem
      (show a ∈ ({z} : Set V)ᶜ from Ne.symm hn))).self_of_nhds z hz rfl
  rintro (rfl : z = a)
  exact ⟨h.point,h.center⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

theorem parametrize (C : Oka.Third.Chart π Z 0 t c d J) (hp : (ideal Z 0).IsPrime)
    (P : ProjectionData π Z U d) (hu : IsPreconnected U) (h0 : 0 ∈ U) :
    ∃ q, Parametrized π (overSet π Z U) U d q := by
  have hn : (away U d).Nonempty := by
    obtain ⟨p,hn,hp⟩ := (C.cover.nz.and_eventually (P.base.eventually_mem h0)).exists
    exact ⟨p,hp,hn⟩
  obtain ⟨q,hq,he,hb⟩ := P.restrict.number hu hn
  refine ⟨q,P.restrict,fun _ hz ↦ hz.2,?_,hn,?_,hq,he,hb⟩
  · rw [overSet_points π Z h0]
    exact central_singleton C.dom
  rw [overSet_inter π Z (show away U d ⊆ U from fun _ h ↦ h.1)]
  exact P.connected_source C hp hu h0

end ANNS.ChapterIII.Parametrization
