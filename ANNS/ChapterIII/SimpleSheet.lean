module

public import ANNS.ChapterIII.HolomorphicImplicit
public import Oka.PrimeCoherence
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # ANNS III.2.43. Simple roots give locally unique holomorphic sections of the first projection -/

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

open Polynomial

theorem simple_vertical {P : Polynomial ℂ} {w : ℂ} (hs : P.Separable) (hw : P.eval w = 0) :
    Function.Injective (fderiv ℂ (fun x ↦ P.eval x) w) := by
  have hn : P.derivative.eval w ≠ 0 := hs.eval₂_derivative_ne_zero (RingHom.id _) hw
  have he := (P.hasStrictDerivAt w).hasStrictFDerivAt_equiv hn
  rw [he.hasFDerivAt.fderiv]
  exact (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hn)).injective

theorem simple_graph [FiniteDimensional ℂ B] {q : B × ℂ}
    (h : SimpleCover c d q.1) (hq : q ∈ good c d) :
    ∃ U W g, Implicit.Graph (polynomialFamily c) univ q.1 q.2 U W g := by
  have hp : (family c q.1).Separable :=
    (branch_ne h.top _).mp (h.sep.self_of_nhds hq.2)
  obtain ⟨r,A,D,ha,_,hs,he⟩ := Implicit.block_inverse (a := q.1) (b := q.2) univ_mem
    (polynomialFamily_analytic c q h.coeff) (simple_vertical hp (w := q.2) hq.1)
  exact Implicit.graph_of_block he ha hs hq.1

theorem simple_lift [FiniteDimensional ℂ B] {q : B × ℂ}
    (h : SimpleCover c d q.1) (hq : q ∈ good c d) :
    ∃ s : B → B × ℂ, AnalyticAt ℂ s q.1 ∧ s q.1 = q ∧
      (∀ᶠ y in 𝓝 q.1, s y ∈ good c d ∧ (s y).1 = y) ∧
      ∀ᶠ w in 𝓝 q, w ∈ good c d → s w.1 = w := by
  obtain ⟨U,W,g,hg⟩ := simple_graph h hq
  refine ⟨fun y ↦ (y,g y),analyticAt_id.prod (hg.analytic _ hg.left),
    Prod.ext rfl hg.base,?_,?_⟩
  · filter_upwards [hg.open_left.mem_nhds hg.left,h.analytic.continuousAt.eventually_ne hq.2]
      with y hy hn
    exact ⟨⟨(hg.iff_graph _ hy _ (hg.maps hy)).mpr rfl,hn⟩,rfl⟩
  filter_upwards [(hg.open_left.prod hg.open_right).mem_nhds
    (show q ∈ U ×ˢ W from ⟨hg.left,hg.right⟩)] with w hw hw'
  exact Prod.ext rfl ((hg.iff_graph _ hw.1 _ hw.2).mp hw'.1).symm

end ANNS.ChapterIII.Parametrization
