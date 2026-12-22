module

public import ANNS.ChapterIII.BumpCokernel
public import ANNS.ChapterIII.HolomorphicClosed
public import Oka.ConvexApproximation

/-! # ANNS III.2.181. Local analytic tests for the given sheaf of complex functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support

def Regular (A : Functions X) {U : Opens X} (f : C(U,ℂ)) : Prop :=
  ∃ s : Coeff A.R U, ∀ y : U, A.ev y s = f y

def extend (f : C(U,ℂ)) (x : X) : ℂ := if h : x ∈ U then f ⟨x,h⟩ else 0

theorem extend_val (f : C(U,ℂ)) (x : U) : extend f x.val = f x :=
  dite_eq_left x.property

theorem regular_iff : Regular A f ↔ Convexity.Hol A U (extend f) := by
  unfold Regular Convexity.Hol
  simp only [extend_val]

variable (c : Coordinate A)

abbrev region (c : Coordinate A) (U : Opens X) : Opens (H c.dim) :=
  ⟨c.e.target ∩ c.e.symm ⁻¹' U,c.e.symm.isOpen_inter_preimage U.isOpen⟩

def back (c : Coordinate A) (U : Opens X) : C(region c U,↥U) where
  toFun z := ⟨c.e.symm z.val,z.property.2⟩
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
    (c.e.continuousOn_symm.mono (show (region c U : Set (H c.dim)) ⊆ c.e.target from
      inter_subset_left))).subtype_mk fun z => z.property.2

theorem mem_region {y : X} (i : y ∈ c.source) (j : y ∈ U) : c.e y ∈ region c U :=
  ⟨c.e.map_source i,by change c.e.symm (c.e y) ∈ U; rwa [c.e.left_inv i]⟩

theorem localized (u : Regular A f) :
    f.comp (back c U) ∈ Holomorphic.compactAlgebra (region c U) := by
  obtain ⟨s,e⟩ := u
  let W := U ⊓ c.source
  have p : Presentation (onOpen A W) (fun y : W => c.e y.val) :=
    (chart_of_le A (show W ≤ c.source from inf_le_right)).presentation c.pres
  let i : Open.up W ⊤ ≤ U := (Open.up_le W).trans inf_le_left
  apply Holomorphic.fill_analytic.mpr
  intro z hz
  let y : W := ⟨c.e.symm z,hz.2,c.e.map_target hz.1⟩
  obtain ⟨g,a,h⟩ := p.localRep y ⊤ trivial (ρ A.R i s)
  have v : c.e y.val = z := c.e.right_inv hz.1
  rw [v] at a
  apply a.congr
  let j : region c U → W :=
    fun t => ⟨(back c U t).val,(back c U t).property,c.e.map_target t.property.1⟩
  have d : Continuous j := (continuous_subtypeVal.comp (back c U).continuous).subtype_mk _
  have q := (d.tendsto ⟨z,hz⟩).eventually h
  have hm : Filter.map Subtype.val (𝓝 (⟨z,hz⟩ : region c U)) = 𝓝 z :=
    (region c U).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq _
  rw [← hm]
  apply Filter.eventually_map.mpr
  filter_upwards [q] with t ht
  have b := ht trivial
  change A.ev ⟨c.e.symm t.val,(Open.up_top W) (j t).property⟩ (ρ A.R i s) =
    g (c.e (c.e.symm t.val)) at b
  rw [A.res,e,c.e.right_inv t.property.1] at b
  exact b.symm.trans (Holomorphic.fill_apply (f.comp (back c U)) t).symm

end ANNS.ChapterIII.Bumping.Runge

