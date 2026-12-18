module

public import ANNS.ChapterIII.RegularBranchBasis
public import ANNS.ChapterIII.BranchDimensionFinite

/-! # ANNS III.2.44. Connected and dense regular parts in arbitrarily small neighbourhoods -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

open Branches SmoothLocus Reduction

theorem regular_avoiding (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hi : Branches.Irreducible R x (setGerm R x A))
    (hb : Branches.Analytic R x (setGerm R x B)) (hn : ¬ setGerm R x A ≤ setGerm R x B)
    {N : Set R.space} (hN : N ∈ 𝓝 x) :
    ∃ U : Opens R.space, x ∈ U ∧ (U : Set R.space) ⊆ N ∧
      IsConnected ((regularPart R A \ B) ∩ (U : Set R.space)) ∧
      A ∩ (U : Set R.space) ⊆ closure ((regularPart R A \ B) ∩ (U : Set R.space)) := by
  obtain ⟨m,hd⟩ := hi.finite_dimension h
  obtain ⟨V,C,ho,hx,hv,hc,he,hd',hG⟩ := regular_basis h hi hd hb hn N hN
  have h1 : C ⊆ (regularPart R A \ B) ∩ V := fun z hz ↦
    ⟨⟨regularPart_iff.mpr ⟨m,(hG hz).2⟩,(hG hz).1⟩,(he hz).2⟩
  have h2 : (regularPart R A \ B) ∩ V ⊆ A ∩ V :=
    fun _ hz ↦ ⟨regularPart_sub ha hz.1.1,hz.2⟩
  exact ⟨⟨V,ho⟩,hx,hv,hc.subset_closure h1 (h2.trans hd'),hd'.trans (closure_mono h1)⟩

theorem regular_neighbourhoods (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hi : Branches.Irreducible R x (setGerm R x A)) {N : Set R.space} (hN : N ∈ 𝓝 x) :
    ∃ U : Opens R.space, x ∈ U ∧ (U : Set R.space) ⊆ N ∧
      IsConnected (regularPart R A ∩ (U : Set R.space)) ∧
      A ∩ (U : Set R.space) ⊆ closure (regularPart R A ∩ (U : Set R.space)) := by
  have hn : ¬ setGerm R x A ≤ setGerm R x ∅ :=
    fun he ↦ hi.2.1 (le_bot_iff.mp he)
  simpa only [Set.sdiff_empty] using regular_avoiding (B := ∅) h ha hi (analytic_bot h x) hn hN

theorem corollary_2_44 (h : IsComplexManifold R) (ha : AnalyticSubset R A)
    (hi : Branches.Irreducible R x (setGerm R x A)) {N : Set R.space} (hN : N ∈ 𝓝 x) :
    ∃ U : Opens R.space, x ∈ U ∧ (U : Set R.space) ⊆ N ∧
      IsConnected (regularPart R A ∩ (U : Set R.space)) ∧
      A ∩ (U : Set R.space) ⊆ closure (regularPart R A ∩ (U : Set R.space)) :=
  regular_neighbourhoods (example_2_31_i h) ha hi hN

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
