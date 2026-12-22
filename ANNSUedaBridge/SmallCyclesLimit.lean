module

public import ANNSUedaBridge.SmallCyclesDisjoint

/-! # ANNS IV.7.4. A sequence of pairwise disjoint compact curves with unbounded degrees. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
variable {x y : S.Surface} {b u v : ℂ}

/-- Every open set containing the center eventually contains the curves.
Every neighborhood of any point of the center eventually meets each curve. -/
structure Accumulating (c : ℕ → ℂ) : Prop where
  small : Small S.f c
  leaves : ∀ n, S.CompactLeaf (c n)
  increasing : StrictMono (fun n => minimalPeriod S.f (c n))
  disjoint : Pairwise (fun i j => Disjoint (S.cycleCurve (c i)) (S.cycleCurve (c j)))
  upper : ∀ U, IsOpen U → S.center ⊆ U → ∀ᶠ n in atTop, S.cycleCurve (c n) ⊆ U
  lower : ∀ x ∈ S.center, ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, (S.cycleCurve (c n) ∩ U).Nonempty

variable {S} {c : ℕ → ℂ}

theorem accumulating (h : Small S.f c) : ∃ c', S.Accumulating c' := by
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop h.periods
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually
    (approach h isOpen_univ (subset_univ _)))
  let ψ := fun n => φ (n+N)
  have hi : StrictMono (fun n : ℕ => n+N) := fun _ _ e => Nat.add_lt_add_right e _
  have ht : Tendsto ψ atTop atTop := (hφ.comp hi).tendsto_atTop
  have hk : StrictMono (fun n => minimalPeriod S.f (c (ψ n))) := hm.comp hi
  have hs : Small S.f (c ∘ ψ) := ⟨fun n => h.cycle (ψ n),h.periods.comp ht,
    fun ε he => ht.eventually (h.shrinks ε he)⟩
  have hl (n : ℕ) : S.CompactLeaf (c (ψ n)) := (hN _ (Nat.le_add_left N n)).1
  exact ⟨c ∘ ψ,hs,hl,hk,fun i j hne => (hl i).disjoint (hl j)
    (fun e => hne (hk.injective e)),fun _ ho hu =>
    (approach hs ho hu).mono fun _ he => he.2,fun _ hx _ hu => hit hs hx hu⟩

end Data

end
end ANNS.ChapterIV.Suspension
