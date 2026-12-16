module

public import ANNS.ChapterII.CechLimitTail
public import ANNS.ChapterII.CechLimitReal

/-! # ANNS II.3.118. Recover the original topology on every stage, without a separation assumption on the limit. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Filter Function Set
open scoped Pointwise
universe u
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [PolynormableSpace ℂ E] (P : StrictPresentation E)
attribute [local instance] groups modules structures
variable [Module ℝ E] [IsScalarTower ℝ ℂ E]
attribute [local instance] reals scalarTower real_smul convex stage_group


variable {U : Set E}

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] in
theorem previous (i k : ℕ) (h : P.embed (i+k) ⁻¹' U ∈ 𝓝 0) :
    P.embed i ⁻¹' U ∈ 𝓝 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have ht := (P.strict (i+k)).continuous.tendsto 0
    rw [map_zero] at ht
    apply ih
    exact mem_of_superset (ht h) fun x hx ↦
      (show P.embed (i+k) x ∈ U from (P.compatible (i+k) x) ▸
        (show P.embed (i+k+1) (P.step (i+k) x) ∈ U from hx))

variable (i : ℕ) (A : P.Neighborhood i)

theorem union_nhds : (⋃ n, P.piece i A n) ∈ 𝓝 0 := by
  have hc : Convex ℝ (⋃ n, P.piece i A n) :=
    (P.piece_mono i A).directed_le.convex_iUnion
      (fun n ↦ (P.tail i A n).property.2.2.linear_image (P.realEmbed _))
  apply P.real_neighborhood hc
  intro j
  apply P.previous j i
  rw [Nat.add_comm j i]
  exact mem_of_superset (P.tail i A j).property.1 fun x hx ↦
    mem_iUnion.mpr ⟨j,x,hx,rfl⟩

theorem induced_zero : 𝓝 (0 : P.stage i) = comap (P.embed i) (𝓝 0) := by
  apply le_antisymm
  · exact tendsto_iff_comap.mp (by simpa only [map_zero] using (P.continuous i).tendsto 0)
  · intro V hv
    obtain ⟨W,⟨hw,hc⟩,hsub⟩ := (nhds_hasBasis_absConvex ℝ (P.stage i)).mem_iff.mp hv
    let B : P.Neighborhood i := ⟨W,hw,hc⟩
    apply Filter.mem_comap.mpr
    refine ⟨_,P.union_nhds i B,?_⟩
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact hsub (P.piece_start i B n x hn)

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation
