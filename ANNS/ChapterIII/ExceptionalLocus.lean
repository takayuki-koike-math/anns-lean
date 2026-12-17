module

public import ANNS.ChapterIII.ExceptionalHypersurface
public import ANNS.ChapterIII.LocalBiholomorphism

/-! # ANNS III.2.15. The precise exceptional locus, including the one-dimensional edge case. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas HolBundle Bundle
open scoped LinearAlgebra.Projectivization Bundle

namespace Tautological

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {p : ℙ ℂ E}

variable (b : E ≃L[ℂ] H (n+1))

theorem noninjective (hn : 0 < n) {z : Total b} (hz : beta b z = 0)
    {U : Set (Total b)} (hU : U ∈ 𝓝 z) : ¬ Set.InjOn (beta b) U := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro h
  obtain ⟨e,he⟩ := (coordinates b).cover z.proj
  let u := ratios e (line b z)
  let f := zeroSection b ∘ point e
  have h0 : f u = z := ext b (point_ratios e he) hz.symm
  have hc : Continuous f := (section_hol b).continuous.comp (continuous_point e)
  have hf : ∀ᶠ v in 𝓝 u, f v ∈ U := hc.continuousAt.eventually
    (show ∀ᶠ w in 𝓝 (f u), w ∈ U by rw [h0]; exact hU)
  obtain ⟨v,hv,hne⟩ := ((hf.filter_mono (nhdsWithin_le_nhds (s := {u}ᶜ))).and
    self_mem_nhdsWithin).exists
  have heq : point e v = point e u := congrArg (line b)
    (h hv (hf.self_of_nhds) rfl)
  exact hne ((ratios_point e v).symm.trans
    ((congrArg (ratios e) heq).trans (ratios_point e u)))

theorem local_iff (z : Total b) :
    (structureAtlas b).LocallyBiholomorphicAt (via b) (beta b) z ↔ beta b z ≠ 0 ∨ n = 0 := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inr hn
    obtain ⟨U,hu,hU⟩ := h.injective
    exact Or.inl fun hz ↦ noninjective b (Nat.pos_of_ne_zero hn) hz hu hU
  · rintro (hz|hn)
    · exact ⟨complement b,punctured E,hz,puncturedIso b,fun _ ↦ rfl⟩
    · subst n
      exact (curveIso b).locally z

theorem remark_2_15 :
    IsProperMap (beta b) ∧ Function.Surjective (beta b) ∧
    (structureAtlas b).Regular (via b) (beta b) ∧
    ∀ z, ¬ (structureAtlas b).LocallyBiholomorphicAt (via b) (beta b) z ↔
      beta b z = 0 ∧ 1 ≤ n := by
  refine ⟨proper b,surjective b,beta_hol b,fun z ↦ ?_⟩
  rw [local_iff,not_or,not_not,Nat.one_le_iff_ne_zero]

end Tautological

end ANNS.ChapterIII.ComplexGeometry
