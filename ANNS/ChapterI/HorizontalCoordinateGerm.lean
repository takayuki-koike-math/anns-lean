module

public import ANNS.ChapterI.HorizontalHolonomy

/-! # I.8.68. Formula (56) in arbitrary transverse charts of the fiber -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.CousinData.Cocycle

open Bundle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [MulAction G F] (c : Cocycle ι X G)

variable [TopologicalSpace F] [ContinuousSMul G F]

variable {H : Type*} [TopologicalSpace H]

/-- Successively change the transverse coordinates. Only the values as germs
are meaningful because each chart is partial. -/
def coordinateWord (a : ℕ → OpenPartialHomeomorph F H) (j : ℕ → ι) (z : ℕ → X) : ℕ → H → H
  | 0 => id
  | k+1 => fun y ↦ a (k+1) (c.transition (j (k+1)) (j k) (z (k+1)) •
      (a k).symm (coordinateWord a j z k y))

theorem coordinateWord_germ (a : ℕ → OpenPartialHomeomorph F H) (j : ℕ → ι) (z : ℕ → X)
    (n : ℕ) (v : F) (h : ∀ k ≤ n,c.transportProduct j z k • v ∈ (a k).source) :
    c.coordinateWord a j z n =ᶠ[𝓝 (a 0 v)]
      (fun y ↦ a n (c.transportProduct j z n • (a 0).symm y)) := by
  have hv : v ∈ (a 0).source := by simpa only [transportProduct,one_smul] using h 0 (Nat.zero_le n)
  induction n with
  | zero =>
    filter_upwards [(a 0).open_target.mem_nhds ((a 0).map_source hv)] with y hy
    simp only [coordinateWord,id_eq,transportProduct,one_smul,(a 0).right_inv hy]
  | succ n ih =>
    have ht : Tendsto (a 0).symm (𝓝 (a 0 v)) (𝓝 v) := by
      simpa only [(a 0).left_inv hv] using ((a 0).continuousAt_symm ((a 0).map_source hv)).tendsto
    have hu := ((show Continuous (fun w : F ↦ c.transportProduct j z n • w) from
      continuous_const.smul continuous_id').tendsto v).comp ht
    filter_upwards [ih (fun k hk ↦ h k (by omega)),
      hu.eventually ((a n).open_source.eventually_mem (h n (by omega)))] with y hy he
    change c.transportProduct j z n • (a 0).symm y ∈ (a n).source at he
    simp only [coordinateWord,hy,(a n).left_inv he,transportProduct,mul_smul]

theorem coordinate_holonomy [FaithfulSMul G F] (hc : c.IsFlat) {x : X} (γ : Path x x)
    (t : ℕ → unitInterval) (j : ℕ → ι) (n : ℕ)
    (h₀ : t 0=0) (h₁ : t (n+1)=1) (hj : j n=j 0) (hx : x ∈ c.U (j 0))
    (ht : ∀ k ≤ n,t k ≤ t (k+1))
    (hs : ∀ k ≤ n,MapsTo γ (Icc (t k) (t (k+1))) (c.U (j k))) (v : F)
    (hv : ∀ b,c.flatMonodromy (F := F) hc (j 0) hx b • v=v)
    (a : ℕ → OpenPartialHomeomorph F H) (ha : a n=a 0)
    (hm : ∀ k ≤ n,c.transportProduct j (fun r ↦ γ (t r)) k • v ∈ (a k).source) :
    let g := c.flatMonodromy (F := F) hc (j 0) hx (MulOpposite.op (MulOpposite.op
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))
    c.coordinateWord a j (fun k ↦ γ (t k)) n (a 0 v)=a 0 v ∧
      c.coordinateWord a j (fun k ↦ γ (t k)) n =ᶠ[𝓝 (a 0 v)]
        (fun u ↦ a 0 (g • (a 0).symm u)) := by
  have he := c.coordinateWord_germ a j _ n v hm
  have hm₀ : v ∈ (a 0).source := by simpa only [transportProduct,one_smul] using hm 0 (Nat.zero_le n)
  rw [ha,← c.flatMonodromy_product (F := F) hc γ t j n h₀ h₁ hj hx ht hs] at he
  refine ⟨?_,he⟩
  simpa only [(a 0).left_inv hm₀,hv] using he.self_of_nhds

end ANNS.CousinData.Cocycle
