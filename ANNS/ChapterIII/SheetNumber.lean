module

public import ANNS.ChapterIII.ProjectionData

/-! # ANNS III.2.43. A positive sheet number bounding every fibre, including exceptional ones -/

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

include P in
theorem count_regular (p : B) (hp : p ∈ away U d) :
    ∀ᶠ y in 𝓝 p, (Points π Z y).ncard = (Points π Z p).ncard :=
  count_eq (P.finite p hp.1) (P.sheet p hp)
    ((P.base.eventually_mem hp.1).mono P.finite)

include P in
theorem count_continuous : ContinuousOn (fun p ↦ (Points π Z p).ncard) (away U d) := by
  intro p hp
  have h : (fun y ↦ (Points π Z y).ncard) =ᶠ[𝓝 p] fun _ ↦ (Points π Z p).ncard :=
    P.count_regular p hp
  exact (continuousAt_const.congr h.symm).continuousWithinAt

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

include P in
theorem number (hu : IsPreconnected U) (hn : (away U d).Nonempty) :
    ∃ q : ℕ, 1 ≤ q ∧ (∀ p ∈ away U d, (Points π Z p).ncard = q) ∧
      ∀ p ∈ U, (Points π Z p).ncard ≤ q := by
  have hd := away_dense P.base hu P.analytic hn
  have hc := away_connected P.base hu P.analytic hn
  obtain ⟨p,hp⟩ := hn
  have he (y : B) (hy : y ∈ away U d) : (Points π Z y).ncard = (Points π Z p).ncard :=
    hc.isPreconnected.constant P.count_continuous hy hp
  refine ⟨_,?_,he,?_⟩
  · obtain ⟨z,hz,hz'⟩ := P.onto hp.1
    exact (Set.ncard_pos (P.finite _ hp.1).finite).mpr ⟨z,hz,hz'⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := ((mem_closure_iff_frequently.mp (hd hx)).and_eventually
    (count_lower (P.finite x hx) (P.lifts x hx))).exists
  exact (hxy (P.finite y hy.1).finite).trans_eq (he y hy)

end ProjectionData

end ANNS.ChapterIII.Parametrization
