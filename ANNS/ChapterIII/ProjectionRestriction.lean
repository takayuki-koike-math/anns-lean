module

public import ANNS.ChapterIII.ConnectedCover

/-! # ANNS III.2.43. Compatibility with the actual restricted analytic set and Oka finite maps -/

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
variable {U D : Set B} {p : B}

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup B] [NormedSpace ℂ B] in
theorem overSet_inter (π : V → B) (Z : Set V) (h : D ⊆ U) :
    overSet π (overSet π Z U) D = overSet π Z D :=
  Set.ext fun _ ↦ ⟨fun e ↦ ⟨e.1.1,e.2⟩,fun e ↦ ⟨⟨e.1,h e.2⟩,e.2⟩⟩

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup B] [NormedSpace ℂ B] in
theorem overSet_eq (hm : MapsTo π Z U) : overSet π Z U = Z :=
  Set.ext fun _ ↦ ⟨And.left,fun h ↦ ⟨h,hm h⟩⟩

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup B] [NormedSpace ℂ B] in
theorem overSet_points (π : V → B) (Z : Set V) (hp : p ∈ U) :
    Points π (overSet π Z U) p = Points π Z p := by
  ext z
  exact ⟨fun e ↦ ⟨e.1.1,e.2⟩,fun e ↦ ⟨⟨e.1,by rw [e.2]; exact hp⟩,e.2⟩⟩

namespace ProjectionData

variable (P : ProjectionData π Z U d)

include P in
theorem restrict_near (z : V) (hz : z ∈ overSet π Z U) :
    ∀ᶠ w in 𝓝 z, w ∈ Z ↔ w ∈ overSet π Z U := by
  have hπ := (P.finite _ hz.2).hol z ⟨hz.1,rfl⟩
  filter_upwards [hπ.continuousAt.eventually (P.base.eventually_mem hz.2)] with w hw
  exact ⟨fun hw' ↦ ⟨hw',hw⟩,And.left⟩

theorem toFinite : FiniteHolomorphic π (overSet π Z U) (⟨U,P.base⟩ : Opens B) := by
  refine ⟨fun _ hz ↦ hz.2,proper_projection P.finite,fun _ hp ↦ ?_,fun z hz ↦ ?_,fun z hz ↦ ?_⟩
  · rw [overSet_points π Z (U := U) hp]
    exact (P.finite _ hp).finite
  · exact analytic_congr ((P.finite _ hz.2).space z ⟨hz.1,rfl⟩) (P.restrict_near z hz)
  exact (P.finite _ hz.2).hol z ⟨hz.1,rfl⟩

include P in
theorem restrict : ProjectionData π (overSet π Z U) U d := by
  refine ⟨P.base,P.analytic,fun _ h ↦ P.toFinite.atPoint h,?_,?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := P.onto hp
    exact ⟨z,⟨hz,hp⟩,rfl⟩
  · intro p hp z hz
    exact ((P.dense p hp z ⟨hz.1.1,hz.2⟩).and_eventually (P.restrict_near z hz.1)).mono
      fun _ h ↦ ⟨h.2.mp h.1.1,h.1.2⟩
  exact fun p hp z hz ↦ (P.sheet _ hp z ⟨hz.1.1,hz.2⟩).congr (P.restrict_near z hz.1)

end ProjectionData

end ANNS.ChapterIII.Parametrization
