module

public import ANNS.ChapterIII.OhsawaSignChange

/-! # ANNS III.2.192. A signed sum with a strictly active summand remains regular at a boundary point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2440000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)

theorem regular_from_side {u : H n → ℝ} {Y : Set (H n)} (a : Defines Y 2 f z)
    (d : ContDiffAt ℝ 2 u z) (m : ∀ᶠ y in 𝓝 z, y ∈ Y → u y = 0)
    (p : 0 < c) (e : ∀ᶠ y in 𝓝 z, f y < 0 → u y ≤ c * f y) :
    fderiv ℝ u z ≠ 0 := by
  have f₂ : ContDiffAt ℝ 2 f z := a.regularity.self_of_nhds
  have t : ∀ᶠ y in 𝓝 z, f y = 0 → u y = 0 := by
    filter_upwards [a.zeroSet,m] with y hy my k using my (hy.mpr k)
  obtain ⟨r,s,w⟩ := Defining.divide (k := 1) a.regularity
    (show Near 2 u z from d.eventually (by norm_num)) a.zero a.regular t
  have r₁ : ContDiffAt ℝ 1 r z := s.self_of_nhds
  have j : c ≤ r z := by
    by_contra! l
    have m : IsLocalMin f z := by
      filter_upwards [r₁.continuousAt.eventually (gt_mem_nhds l),w,e] with y hy wy ey
      show f z ≤ f y
      rw [a.zero]
      by_contra! neg
      exact (ey neg).not_gt (wy.symm ▸ mul_lt_mul_of_neg_right hy neg)
    exact a.regular m.fderiv_eq_zero
  rw [Defining.first_change (f₂.differentiableAt (by norm_num))
    (r₁.differentiableAt (by simp)) w a.zero]
  exact smul_ne_zero (p.trans_le j).ne' a.regular

theorem Signed.of_bounded (h : Signed A Ω ρ x) (d : A.RealCOn ∞ σ univ)
    (p : 0 < c) (i : ∀ᶠ y in 𝓝 x, y ∈ Ω → σ y ≤ c * ρ y)
    (m : ∀ᶠ y in 𝓝 x, y ∉ Ω → c * ρ y ≤ σ y)
    (w : ∀ y ∈ ∂₀ Ω, σ y = 0) : Signed A Ω σ x := by
  refine ⟨h.edge,Eventually.of_forall fun _ => d _ trivial,?_,?_,?_⟩
  · obtain ⟨j,t,u,_⟩ := h.regular
    refine ⟨j,t,u,regular_from_side (h.chart t u)
      (((Atlas.realC_iff t u).mp (d x trivial)).of_le (by simp)) ?_ p ?_⟩
    · exact Eventually.of_forall fun y hy => w _ hy
    filter_upwards [(j.e.tendsto_symm u).eventually (i.and h.side)] with y hy e
    exact hy.1 (hy.2.mpr e)
  · filter_upwards [h.side,i,m] with y hy a b
    refine ⟨fun l => (a l).trans_lt (mul_neg_of_pos_of_neg p (hy.mp l)),?_⟩
    intro l
    by_contra r
    exact l.not_ge ((mul_nonneg p.le (not_lt.mp (mt hy.mpr r))).trans (b r))
  filter_upwards [h.side,h.zero,i,m] with y hy hz a b
  refine ⟨w y,fun l => hz.mpr ?_⟩
  rcases lt_trichotomy (ρ y) 0 with r|r|r
  · exact False.elim (l.not_lt ((a (hy.mpr r)).trans_lt (mul_neg_of_pos_of_neg p r)))
  · exact r
  exact False.elim (l.symm.not_lt ((mul_pos p r).trans_le (b (mt hy.mp r.not_gt))))

end ANNS.ChapterIII.Ohsawa.Hartogs
