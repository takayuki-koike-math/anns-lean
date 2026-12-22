module

public import ANNSUedaBridge.SteinPrimitives

/-! # ANNS IV.1.36. Surjectivity at all late stages in the finite-dimensional case. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions Panels
open scoped Panels Functions
namespace Shrinking.SteinSequence
variable (S : SteinSequence C)

variable [T2Space X]

/-- Every individual class is already represented from some stage on. -/
theorem eventually_represented (hc : IsCompact C) (x : (convergent C).HOne) :
    ∀ᶠ n in atTop,x ∈ (S.panels n).toGerm.range := by
  obtain ⟨n,v,hv⟩ := Families.generates_of_stein S.panels hc S.steinCofinal x
  filter_upwards [eventually_ge_atTop n] with m hm
  exact ⟨S.res hm v,(S.res_class hm v).trans hv⟩

theorem eventually_surjective (hc : IsCompact C)
    (hf : FiniteDimensional ℂ (convergent C).HOne) :
    ∀ᶠ n in atTop,Surjective (S.panels n).toGerm := by
  let e := Module.finBasis ℂ (convergent C).HOne
  have he := eventually_all.mpr (fun i => S.eventually_represented hc (e i))
  filter_upwards [he] with n hn
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← e.span_eq]
  exact Submodule.span_le.mpr (range_subset_iff.mpr hn)

theorem proposition_1_43_ii (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
    (hf : FiniteDimensional ℂ (convergent C).HOne) (N : ℕ) :
    ∃ n > N,∃ m,∃ l : n < m,S.Full l := by
  obtain ⟨n,hN,hs⟩ := ((eventually_gt_atTop N).and (S.eventually_surjective hc hf)).exists
  have ht := Families.corollary_1_42 (id : Panels C → Panels C) hr hc hf
  obtain ⟨m,l,h⟩ := S.proposition_1_43_i hr hc ht n
  exact ⟨n,hN,m,l,h,hs⟩

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
