module

public import Oka.CutJets

/-! Passing to the limit in a relation between two finite rows over a local ring, with no topology or finiteness hypothesis on the receiving module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {I J : Type} [Fintype I] [Fintype J]

open IsLocalRing

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
variable (f : (I → R) →ₗ[R] N) (g : (J → R) →ₗ[R] N)

def relation : ((I ⊕ J) → R) →ₗ[R] N where
  toFun a := f (a ∘ Sum.inl) - g (a ∘ Sum.inr)
  map_add' a b := by
    change f ((a ∘ Sum.inl) + (b ∘ Sum.inl)) - g ((a ∘ Sum.inr) + (b ∘ Sum.inr)) = _
    rw [map_add,map_add]
    abel
  map_smul' c a := by
    change f (c • (a ∘ Sum.inl)) - g (c • (a ∘ Sum.inr)) = c • _
    rw [map_smul,map_smul,smul_sub]

theorem linear_limit [IsNoetherianRing R] [IsLocalRing R] {c : ℂ →+* R}
    {u : I → R} {v : J → R} {a : ℕ → I → R} {b : ℕ → J → R}
    (ha : ∀ k : ℕ, ∀ i, Cut.Approx c (maximalIdeal R ^ k) (fun n => u i - a n i))
    (hb : ∀ k : ℕ, ∀ i, Cut.Approx c (maximalIdeal R ^ k) (fun n => v i - b n i))
    (h : ∀ n, f (a n) = g (b n)) : f u = g v := by
  let w := Sum.elim u v
  let t := fun n => Sum.elim (a n) (b n)
  suffices w ∈ LinearMap.ker (relation f g) from sub_eq_zero.mp this
  refine Cut.krull_rows (c := c) (maximalIdeal R) (inferInstance : (maximalIdeal R).IsMaximal).ne_top _ w
    (fun n => w - t n) ?_ ?_
  · rintro k (i|j)
    · exact ha k i
    · exact hb k j
  intro n
  rw [sub_sub_cancel,LinearMap.mem_ker]
  exact sub_eq_zero.mpr (h n)
end Oka.Grauert.Forster
