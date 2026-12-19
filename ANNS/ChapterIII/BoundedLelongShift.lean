module

public import ANNS.ChapterIII.LelongManifold

/-! # ANNS III.2.102. Bounded perturbations on punctured neighbourhoods, with poles allowed on both sides -/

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
namespace Atlas

open Plurisubharmonic Plurisubharmonic.LelongNumber
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

theorem punctured_coordinates (a : Chart X) (hx : x ∈ a.e.source) :
    Tendsto a.e.symm (𝓝[≠] a.e x) (𝓝[≠] x) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(a.e.tendsto_symm hx).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (a.e.open_target.mem_nhds (a.e.map_source hx)),
    self_mem_nhdsWithin] with z hz he
  exact fun e ↦ he ((a.e.right_inv hz).symm.trans (congrArg a.e e))

theorem lelong_bounded (A : Atlas X) {M N : ℝ}
    (h : ∀ᶠ y in 𝓝[≠] x,u y ≤ v y + (M : WithBot ℝ))
    (h' : ∀ᶠ y in 𝓝[≠] x,v y ≤ u y + (N : WithBot ℝ)) :
    A.lelong u x = A.lelong v x :=
  dominated_congr (u := u ∘ (A.chart x).e.symm) (v := v ∘ (A.chart x).e.symm)
    ⟨M,(punctured_coordinates (A.chart x) (A.mem x)).eventually h⟩
    ⟨N,(punctured_coordinates (A.chart x) (A.mem x)).eventually h'⟩

theorem lelong_congr (A : Atlas X) (h : u =ᶠ[𝓝[≠] x] v) :
    A.lelong u x = A.lelong v x :=
  LelongNumber.congr (u := u ∘ (A.chart x).e.symm) (v := v ∘ (A.chart x).e.symm)
    ((punctured_coordinates (A.chart x) (A.mem x)).eventually h)

end Atlas
end ANNS.ChapterIII.ComplexGeometry
