module

public import ANNS.ChapterIII.PuncturedBase

/-! # ANNS III.2.43. The plane-curve illustration over a punctured disc in arbitrary small boxes -/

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

namespace Plane

theorem curve {n : ℕ} {A : Set (Space n)} (hA : AnalyticSetAt A 0) (ha : 0 ∈ A)
    (hp : (ideal A 0).IsPrime) (hd : ringKrullDim (Oka.Third.LocalRing A 0) = (1:ℕ)) :
    ∃ (L : Change n 1) (d : Space 1 → ℂ) (q : ℕ), 1 ≤ q ∧
      (∀ᶠ y in 𝓝 0, d y = 0 ↔ y = 0) ∧ ArbitrarilySmall A L d q := by
  obtain ⟨L,Y,h,he⟩ := formula_160 hA ha hd
  rw [ideal_eq he] at hp
  obtain ⟨t,k,c,M⟩ := h.primitive hp
  obtain ⟨d,J,C,hJ⟩ := M.chart h (Oka.Grauert.Coordinate.variable_ne_zero (0 : Fin 1))
  have hz : d 0 = 0 := Classical.byContradiction fun hn ↦ hJ.self_of_nhds hn variable_zero
  obtain ⟨q,hq,hs⟩ := boxes_of_chart C hp he
  exact ⟨L,d,q,hq,isolated C.cover.analytic C.cover.nz hz,hs⟩

theorem plane_curve {f : Space 2 → ℂ} (hf : AnalyticAt ℂ f 0) (he : f 0 = 0)
    (hi : Irreducible (ofFun f hf)) :
    ∃ (L : Change 2 1) (d : Space 1 → ℂ) (q : ℕ), 1 ≤ q ∧
    ∀ E ∈ 𝓝 (0 : Space 2), ∀ δ : ℝ, 0 < δ →
      ∃ r s, 0 < r ∧ r < δ ∧ 0 < s ∧ s < δ ∧ box L r s ⊆ E ∧
        away (disc 1 r) d = disc 1 r \ {0} ∧
        Parametrized (project L) (locus f ∩ box L r s) (disc 1 r) d q := by
  obtain ⟨L,d,q,hq,hd,h⟩ := curve (A := locus f) (analytic hf) he (prime hf hi)
    (dimension hf he hi.ne_zero)
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff_ball.mp hd
  refine ⟨L,d,q,hq,fun E hE δ hδ ↦ ?_⟩
  obtain ⟨r,s,hr,hra,hs,hsa,he',hP⟩ := h E hE _ (lt_min hδ ha)
  refine ⟨r,s,hr,(lt_min_iff.mp hra).1,hs,(lt_min_iff.mp hsa).1,he',?_,hP⟩
  ext p
  have hl (hp : p ∈ disc 1 r) := ha' p (Metric.ball_subset_ball (lt_min_iff.mp hra).2.le hp)
  exact and_congr_right fun hp ↦ (hl hp).not

end Plane

end ANNS.ChapterIII.Parametrization
