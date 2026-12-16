module

public import ANNS.ChapterII.ParallelLinearFrame

/-! # ANNS II.3.65, II.3.73, II.3.83. Characterize parallel sections by local constancy in one flat frame near each point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal OrderedCech
open Filter Topology
open scoped ContDiff Manifold

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] {c : CousinData.Cocycle J M B} (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

theorem realize_local {U : Opens M} (w : M → Fin r → ℂ) {x : M}
    (hx : x ∈ U) (i : J) (hi : x ∈ c.U i)
    (h : ∀ᶠ z in 𝓝 x, c.transition i (c.cover z).choose z • w z =
                      c.transition i (c.cover x).choose x • w x) :
    ∃ V : Opens M, x ∈ V ∧ V ≤ U ∧ ∃ b : Parallel.sectionGroup c hc A V,
      ∀ z ∈ V, value hc A V z b = w z := by
  obtain ⟨W,hw,k,hW⟩ := shrink E U x hx
  obtain ⟨b,_,hb⟩ := realize_at hc A hw i hi (c.transition i (c.cover x).choose x • w x)
  have g : ∀ᶠ z in 𝓝 x, z ∈ W ∧ value hc A W z b = w z := by
    filter_upwards [W.isOpen.eventually_mem hw,h,hb,(c.isOpen_U i).eventually_mem hi]
      with z hz hz' he hi'
    refine ⟨hz,?_⟩
    rw [he,← hz',c.transition_inverse i _ hi' (c.cover z).choose_spec,inv_smul_smul]
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp g
  let j : (⟨V,hVo⟩ : Opens M) ≤ W := fun _ hz ↦ (hV hz).1
  refine ⟨⟨V,hVo⟩,hxV,j.trans k,Parallel.restriction c hc A j b,fun z hz ↦ ?_⟩
  exact (value_restrict hc A j b hz).trans (hV hz).2

theorem realize_iff (U : Opens M) (w : M → Fin r → ℂ) :
    (∃! b : Parallel.sectionGroup c hc A U, ∀ x ∈ U, value hc A U x b = w x) ↔
    ∀ x ∈ U, ∃ i : J, x ∈ c.U i ∧ ∀ᶠ z in 𝓝 x,
      c.transition i (c.cover z).choose z • w z = c.transition i (c.cover x).choose x • w x := by
  constructor
  · rintro ⟨b,hb,_⟩ x hx
    obtain ⟨i,hi⟩ := c.cover x
    refine ⟨i,hi,?_⟩
    filter_upwards [U.isOpen.eventually_mem hx,locally_constant hc A b i hx hi] with z hz e
    rwa [← hb z hz,← hb x hx]
  · intro h
    have l (x : U) : ∃ V : Opens M, x.val ∈ V ∧ V ≤ U ∧
        ∃ b : Parallel.sectionGroup c hc A V, ∀ z ∈ V, value hc A V z b = w z := by
      obtain ⟨i,hi,hi'⟩ := h x x.property
      exact realize_local hc A w x.property i hi hi'
    choose V hv i b hb using l
    have cov : U ≤ iSup V := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hv ⟨x,hx⟩⟩
    have hs : (Parallel.presheaf c hc A).IsCompatible V b := by
      intro p q
      change Parallel.restriction c hc A (show V p ⊓ V q ≤ V p from inf_le_left) (b p) =
        Parallel.restriction c hc A inf_le_right (b q)
      apply value_ext hc A
      intro z hz
      rw [value_restrict _ _ _ _ hz,value_restrict _ _ _ _ hz,hb p z hz.1,hb q z hz.2]
    obtain ⟨a,ha,_⟩ := TopCat.Sheaf.existsUnique_gluing' (Parallel.sheaf c hc A)
      V U (fun j ↦ homOfLE (i j)) cov
      (fun j ↦ show (Parallel.sheaf c hc A).obj.obj (op (V j)) from b j) hs
    have he (x : M) (hx : x ∈ U) : value hc A U x a = w x := by
      let j : U := ⟨x,hx⟩
      have e : Parallel.restriction c hc A (i j) a = b j := ha j
      rw [← value_restrict hc A (i j) a (hv j),e,hb j _ (hv j)]
    exact ⟨a,he,fun b h ↦ value_ext hc A fun x hx ↦ (h x hx).trans (he x hx).symm⟩

end ANNS.ChapterII.LocalDeRham.LinearPull
