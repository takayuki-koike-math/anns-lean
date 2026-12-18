module

public import ANNS.ChapterIII.CutPolydiscs

/-! # ANNS III.2.43. Local parametrization, with a fixed projection, exceptional equation and degree -/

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

open Metric
variable {A Y : Set (Space n)} {L : Change n m} {d : Space m → ℂ}

/-- The projection, exceptional germ and degree are chosen before shrinking. -/
def ArbitrarilySmall (A : Set (Space n)) (L : Change n m) (d : Space m → ℂ) (q : ℕ) : Prop :=
  ∀ E ∈ 𝓝 (0 : Space n), ∀ δ : ℝ, 0 < δ →
    ∃ r s, 0 < r ∧ r < δ ∧ 0 < s ∧ s < δ ∧ box L r s ⊆ E ∧
      Parametrized (project L) (A ∩ box L r s) (disc m r) d q

theorem stable_degree {q q' : ℕ} {r s : ℝ}
    (hd : ∃ᶠ y in 𝓝 (0 : Space m), d y ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (h : Parametrized (project L) (overSet (project L) Y (disc m r)) (disc m r) d q)
    (h' : Parametrized (project L) (overSet (project L) Y (disc m s)) (disc m s) d q') :
    q = q' := by
  obtain ⟨p,hp,hu,hv⟩ := (hd.and_eventually ((isOpen_ball.eventually_mem
    (mem_ball_self (x := (0 : Space m)) hr)).and (isOpen_ball.eventually_mem
      (mem_ball_self (x := (0 : Space m)) hs)))).exists
  have he := h.degree p ⟨hu,hp⟩
  have he' := h'.degree p ⟨hv,hp⟩
  rw [overSet_points _ _ (U := disc m r) hu] at he
  rw [overSet_points _ _ (U := disc m s) hv] at he'
  exact he.symm.trans he'

theorem boxes_of_chart {c : Fin (k+1) → Space m → ℂ} {t : Space n → ℂ}
    {J : Space m × ℂ → Space n} (C : Oka.Third.Chart (project L) Y 0 t c d J)
    (hp : (ideal Y 0).IsPrime) (he : ∀ᶠ z in 𝓝 0, z ∈ A ↔ z ∈ Y) :
    ∃ q : ℕ, 1 ≤ q ∧ ArbitrarilySmall A L d q := by
  obtain ⟨r,s,q,hr,_,_,_,_,hb,hq⟩ := in_boxes C hp he univ_mem zero_lt_one
  refine ⟨q,hq.positive,?_⟩
  intro E hE δ hδ
  obtain ⟨u,v,j,hu,hu',hv,hv',hs,he',hj⟩ := in_boxes C hp he hE hδ
  have eq : q = j := stable_degree (L := L) (Y := Y) C.cover.nz hr hu
    (hb ▸ hq) (he' ▸ hj)
  exact ⟨u,v,hu,hu',hv,hv',hs,eq.symm ▸ hj⟩

theorem theorem_2_43 (hA : AnalyticSetAt A 0) (ha : 0 ∈ A) (hp : (ideal A 0).IsPrime)
    (hd : ringKrullDim (Oka.Third.LocalRing A 0) = m) :
    ∃ (L : Change n m) (d : Space m → ℂ) (q : ℕ), AnalyticAt ℂ d 0 ∧
      (∃ᶠ y in 𝓝 0, d y ≠ 0) ∧ 1 ≤ q ∧ ArbitrarilySmall A L d q := by
  obtain ⟨L,Y,h,he⟩ := formula_160 hA ha hd
  rw [ideal_eq he] at hp
  obtain ⟨t,k,c,M⟩ := h.primitive hp
  obtain ⟨d,J,C,_⟩ := M.chart h (one_ne_zero : (1 : HolGerm (Space m)) ≠ 0)
  obtain ⟨q,hq,hs⟩ := boxes_of_chart C hp he
  exact ⟨L,d,q,C.cover.analytic,C.cover.nz,hq,hs⟩

end ANNS.ChapterIII.Parametrization
