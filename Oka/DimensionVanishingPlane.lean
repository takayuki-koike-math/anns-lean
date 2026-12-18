module

public import Oka.DimensionVanishingReciprocal

/-! A plane open pulled back by one holomorphic function preserves Steinness, with no regularity of its boundary. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W T : Opens X} {K L E F : Set X} {n k : ℕ}

theorem plane [T2Space X] (h : SteinOpen A V) (s : (onOpen A V).Global) (D : Set ℂ)
    (i : W ≤ V) (e : ∀ x : V, x.val ∈ W ↔ (onOpen A V).val s x ∈ D) :
    SteinOpen A W := by
  let l : W → V := Set.inclusion i
  let c := chart_of_le A i
  obtain ⟨a,ha⟩ := c.globals s
  apply c.stein h
  intro K hK
  let H := (onOpen A W).hull K
  let L := (onOpen A V).hull (l '' K)
  have hL : IsCompact L := IsStein.convex h _ (hK.image c.emb.continuous)
  have hC : IsCompact (closure (l '' H)) := by
    refine hL.of_isClosed_subset isClosed_closure (closure_minimal ?_ hL.isClosed)
    rintro _ ⟨x,hx,rfl⟩
    exact hull_maps (j := l) c.globals hx
  have hsub : closure (l '' H) ⊆ Set.range l := by
    intro y hy
    suffices hv : y.val ∈ W from ⟨⟨y.val,hv⟩,Subtype.ext rfl⟩
    apply (e y).mpr
    by_contra bad
    let z := (onOpen A V).val s y
    have ne (x : W) : (onOpen A W).val a x ≠ z := by
      rw [ha]
      intro t
      apply bad
      change z ∈ D
      rw [← t]
      exact (e (l x)).mp x.property
    obtain ⟨r,hr⟩ := gap (c.calculus h) a z ne hK
    let B := {x : V | 1 ≤ r * ‖(onOpen A V).val s x - z‖}
    have cb : IsClosed B := isClosed_le continuous_const
      (continuous_const.mul (((onOpen A V).continuous s).sub continuous_const).norm)
    have bl : l '' H ⊆ B := by
      rintro _ ⟨x,hx,rfl⟩
      change 1 ≤ r * ‖(onOpen A V).val s (Set.inclusion i x) - z‖
      rw [← ha]
      exact hr x hx
    have t : 1 ≤ r * ‖(onOpen A V).val s y - z‖ := closure_minimal bl cb hy
    simp [z] at t
    exact not_le_of_gt zero_lt_one t
  have hh : IsCompact (l ⁻¹' closure (l '' H)) := by
    apply c.emb.isEmbedding.isCompact_iff.mpr
    rwa [image_preimage_eq_of_subset hsub]
  exact hh.of_isClosed_subset ((onOpen A W).hull_closed K)
    (fun x hx => subset_closure (mem_image_of_mem l hx))
end Oka.Grauert.DimensionVanishing
