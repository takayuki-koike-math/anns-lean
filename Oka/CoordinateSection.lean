module

public import Oka.CoordinatePatch

/-! Analytic representatives respect ring operations and restrictions. Equality of representatives detects local equality of sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Coordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing RingTheory.Sequence
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {I : Type} [Fintype I] {p : Y} {U V : Opens Y}
variable (c : Patch B I)

theorem restrict (j : V ≤ U) (h : p ∈ V) (a : Coeff B.R U) :
    atPoint c h (ρ B.R j a) = atPoint c (j h) a := by
  apply (represents c _ _ (hol c (j h) a)).mpr
  filter_upwards [agrees c (j h) a] with y hy
  intro k
  exact (B.res j ⟨y,k⟩ a).trans (hy (j k))

theorem local_eq (h : p ∈ U) (s t : Coeff B.R U)
    (e : atPoint c h s = atPoint c h t) :
    ∃ (V : Opens Y) (_ : p ∈ V) (i : V ≤ U), ρ B.R i s = ρ B.R i t := by
  have a := (represents c h s (hol c h t)).mp e
  have w := U.isOpen.mem_nhds h
  obtain ⟨V,hv,ho,hp⟩ := mem_nhds_iff.mp (a.and (agrees c h t) |>.and w)
  let i : (⟨V,ho⟩ : Opens Y) ≤ U := fun y hy => (hv hy).2
  refine ⟨⟨V,ho⟩,hp,i,B.ext fun y => ?_⟩
  rw [B.res,B.res]
  obtain ⟨hs,ht⟩ := (hv y.property).1
  exact (hs (i y.property)).trans (ht (i y.property)).symm

theorem add (h : p ∈ U) (s t : Coeff B.R U) :
    atPoint c h (s+t) = atPoint c h s + atPoint c h t := by
  apply (represents c h (s+t) ((hol c h s).add (hol c h t))).mpr
  filter_upwards [agrees c h s,agrees c h t] with y hy he
  intro k
  rw [map_add,hy k,he k]
  rfl

theorem mul (h : p ∈ U) (s t : Coeff B.R U) :
    atPoint c h (s*t) = atPoint c h s * atPoint c h t := by
  apply (represents c h (s*t) ((hol c h s).mul (hol c h t))).mpr
  filter_upwards [agrees c h s,agrees c h t] with y hy he
  intro k
  rw [map_mul,hy k,he k]
  rfl
end Oka.Grauert.Coordinate
