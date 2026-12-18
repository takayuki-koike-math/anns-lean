module

public import Oka.EulerTail

/-! Upper semicontinuity and analytic jump sets for every signed tail. Consecutive tails detect constancy of a single degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {C : Tower S} {h : ℕ → Y → ℕ} {m : ℕ}

variable {D c}
variable (r : ∀ p, Calculates D c h p) (hr : Coherent S (SheafOfModules.unit S))
include r hr

theorem alternating_equations (n : ℕ) (j : ℤ) (p : Y) :
    EquationsAt B {y | j ≤ alternating h n y} p := by
  obtain ⟨C,O,m,hp,hc,hb,w⟩ := r p
  obtain ⟨U,J,P,hu,t⟩ := hc.descend hr hb hp n
  obtain ⟨fJ⟩ := t.finite
  obtain ⟨z,e⟩ := t.sum w
  apply LocalRank.analytic_rank_lt p (LocalRank.relations D P.m) hu (z-j+1).toNat
  intro x
  change j ≤ alternating h n x.val ↔ (LocalRank.evaluated D P.m x).rank < _
  rw [← rowRank_on D P.m x.property]
  have := e x.val x.property
  omega

theorem alternating_jump (n : ℕ) (j : ℤ) :
    AnalyticSubset B {y | j ≤ alternating h n y} :=
  analytic_iff_equations.mpr (alternating_equations r hr n j)

theorem alternating_upper (n : ℕ) : UpperSemicontinuous (alternating h n) := by
  refine upperSemicontinuous_iff_isOpen_preimage.mpr fun j => ?_
  simpa only [Set.compl_ofPred,Set.preimage,Set.mem_Iio,not_le] using
    (alternating_jump r hr n j).closed.isOpen_compl

theorem alternating_near (n : ℕ) (p : Y) :
    ∀ᶠ y in 𝓝 p, alternating h n y ≤ alternating h n p := by
  have e := (alternating_upper r hr n).isOpen_preimage (alternating h n p + 1)
  filter_upwards [e.mem_nhds (show alternating h n p < alternating h n p + 1 by omega)] with y hy
  change alternating h n y < alternating h n p + 1 at hy
  omega

theorem constant_degree (n : ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, h n y = h n p) ↔
      (∀ᶠ y in 𝓝 p, alternating h n y = alternating h n p) ∧
      (∀ᶠ y in 𝓝 p, alternating h (n+1) y = alternating h (n+1) p) := by
  rw [← eventually_and]
  apply eventually_congr
  filter_upwards [alternating_near r hr n p,alternating_near r hr (n+1) p] with y a b
  have s := (r y).step n
  have t := (r p).step n
  omega
end Oka.Grauert.Perfect
