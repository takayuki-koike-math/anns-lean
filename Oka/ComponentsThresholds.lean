module

public import Oka.ComponentsPartition

/-! All positive thresholds in all degrees form one locally finite family when high degrees vanish locally and the upper level sets are analytic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}
variable {K F : Set Y} {P Q : Set Y}
variable (v : ℕ → Y → ℕ)

def threshold (i : ℕ × ℕ) := {y | i.2 + 1 ≤ v i.1 y}

structure RankConditions (B : Functions Y) (v : ℕ → Y → ℕ) : Prop where
  analytic : ∀ i, AnalyticSubset B (threshold v i)
  vanishes : ∀ p, ∃ m : ℕ, ∀ᶠ y in 𝓝 p, ∀ q ≥ m, v q y = 0

omit [TopologicalSpace Y] in
theorem same {x y : Y} : (∀ i, x ∈ threshold v i ↔ y ∈ threshold v i) ↔
    ∀ q, v q x = v q y := by
  constructor
  · intro h q
    have k (m : ℕ) : m+1 ≤ v q x ↔ m+1 ≤ v q y := h (q,m)
    have a := k (v q x)
    have t := k (v q y)
    omega
  intro h i
  simp only [threshold,Set.mem_ofPred_eq,h]

variable (h : RankConditions B v)
include h
theorem upper (q : ℕ) (p : Y) : ∀ᶠ y in 𝓝 p, v q y ≤ v q p := by
  have k := h.analytic (q,v q p)
  have i : p ∉ threshold v (q,v q p) := Nat.not_succ_le_self _
  filter_upwards [k.closed.isOpen_compl.mem_nhds i] with y e
  exact le_of_not_gt e

theorem locally_finite_thresholds : LocallyFinite (threshold v) := by
  intro p
  obtain ⟨m,e⟩ := h.vanishes p
  have w := eventually_all.mpr fun j : Fin m => upper v h j.val p
  obtain ⟨U,u,o,k⟩ := mem_nhds_iff.mp (e.and w)
  let T := Finset.univ.sup fun j : Fin m => v j.val p
  refine ⟨U,o.mem_nhds k,((finite_Iio m).prod (finite_Iio T)).subset ?_⟩
  rintro ⟨q,r⟩ ⟨y,t,d⟩
  change r+1 ≤ v q y at t
  have hq : q < m := lt_of_not_ge fun l => by rw [(u d).1 q l] at t; omega
  let j : Fin m := ⟨q,hq⟩
  exact ⟨hq,t.trans (((u d).2 j).trans (Finset.le_sup (f := fun i : Fin m => v i.val p) (Finset.mem_univ j)))⟩
end Oka.Grauert.Components
