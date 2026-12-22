module

public import ANNSUedaBridge.ConvexCoordinates

/-! # ANNS V.3.6. A system of neighborhoods from a locally holomorphic modulus. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterV.Pseudoconvexity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open TopologicalSpace Metric
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open Cartan Cartan.Boundary
variable {X E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {Z U W : Set X} {x : X} {n : ℕ} {z : ℂ} {r : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)


variable {u : X → ℝ}

theorem lower {K : Set X} (hc : IsCompact K) (hu : ContinuousOn u K)
    (hp : ∀ x ∈ K, 0 < u x) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c < u x := by
  rcases K.eq_empty_or_nonempty with he|hn
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn hn hu
  exact ⟨u x/2,half_pos (hp x hx),fun y hy => (half_lt_self (hp x hx)).trans_le (hm hy)⟩

theorem basis_of_modulus [IsManifold Iₑ ∞ X] [T2Space X] [LocallyCompactSpace X]
    (j : E ≃L[ℂ] H n) (hc : IsCompact Z)
    (ho : IsOpen W) (hz : Z ⊆ W) (h₀ : ∀ x ∈ Z, u x = 0)
    (hp : ∀ x ∈ W \ Z, 0 < u x)
    (hd : ∀ x ∈ W, ∃ f : X → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt Iₑ 𝓘(ℂ) ∞ f y ∧ u y = ‖f y‖) :
    Basis E Z := by
  have ht (x : X) (hx : x ∈ W) : ContinuousAt u x := by
    obtain ⟨f,hf⟩ := hd x hx
    exact hf.self_of_nhds.1.continuousAt.norm.congr (hf.mono fun _ h => h.2.symm)
  intro U hU hZ
  obtain ⟨K,hK,hi,hsub⟩ := exists_compact_between hc (hU.inter ho) (subset_inter hZ hz)
  have hb : K \ interior K ⊆ W \ Z :=
    fun _ h => ⟨(hsub h.1).2,fun hx => h.2 (hi hx)⟩
  obtain ⟨c,hc',hl⟩ := lower (u := u) (hK.diff isOpen_interior)
    (fun x hx => (ht x (hb hx).1).continuousWithinAt) (fun x hx => hp x (hb hx))
  let V := {x | x ∈ interior K ∧ u x < c}
  have hv : V ⊆ K := fun _ h => interior_subset h.1
  have hcl : closure V ⊆ interior K := by
    intro x hx
    have hk := (closure_minimal hv hK.isClosed) hx
    by_contra h
    have he : {y | c < u y} ∈ 𝓝 x :=
      (ht x (hsub hk).2).eventually (lt_mem_nhds (hl x ⟨hk,h⟩))
    obtain ⟨_,hy,hy'⟩ := mem_closure_iff_nhds.mp hx _ he
    exact lt_asymm hy hy'.2
  refine ⟨V,⟨?_,?_⟩,fun x hx => ⟨hi hx, (h₀ x hx).trans_lt hc'⟩,
    fun _ hx => (hsub (hv hx)).1⟩
  · exact isOpen_iff_mem_nhds.mpr fun x hx => inter_mem (isOpen_interior.mem_nhds hx.1)
      ((ht x (hsub (hv hx)).2).eventually (gt_mem_nhds hx.2))
  intro x hx
  have hk := hcl hx.1
  obtain ⟨f,hf⟩ := hd x (hsub (interior_subset hk)).2
  obtain ⟨e,he,h₁,h₂⟩ := chart j x
  refine of_sublevel (f := f) (c := c) e he h₁ h₂ (hf.mono fun _ h => h.1) ?_
  filter_upwards [hf,isOpen_interior.mem_nhds hk] with y hy hy'
  exact (and_iff_right hy').trans (by rw [hy.2])

end
end ANNS.ChapterV.Pseudoconvexity
