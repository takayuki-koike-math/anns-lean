module

public import Oka.VariationSupport
public import Oka.AnalyticSetsIdentity
public import Oka.Remmert

/-! At a point with a domain as local ring, an analytic cover by two sets contains a neighbourhood in one of them. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Variation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing AnalyticSets
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {p : Y} {E Z : Set Y}

theorem separate (a : AnalyticSubset B E) (h : p ∉ interior E) :
    ∃ (U : Opens Y) (hp : p ∈ U) (g : Coeff B.R U),
      StalkRing.germ B.R hp g ≠ 0 ∧ ∀ x : U, x.val ∈ E → B.ev x g = 0 := by
  obtain ⟨U,hp,n,s,hs⟩ := a p
  have t : ∃ i, StalkRing.germ B.R hp (s i) ≠ 0 := by
    by_contra! k
    apply h
    rw [mem_interior_iff_mem_nhds]
    have w (i : Fin n) : ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, B.ev ⟨y,hy⟩ (s i) = 0 := by
      obtain ⟨V,hv,j,e⟩ := StalkRing.vanishes (k i)
      filter_upwards [V.isOpen.mem_nhds hv] with y hy _
      exact (B.res j ⟨y,hy⟩ (s i)).symm.trans (by rw [e,map_zero])
    filter_upwards [U.isOpen.mem_nhds hp,eventually_all.mpr w] with y hy he
    exact (hs ⟨y,hy⟩).mpr (fun i => he i hy)
  obtain ⟨i,hi⟩ := t
  exact ⟨U,hp,s i,hi,fun x hx => (hs x).mp hx i⟩

theorem interior_or (d : DomainAt (unthick B) p)
    (a : AnalyticSubset B E) (t : AnalyticSubset B Z)
    (h : ∀ᶠ y in 𝓝 p, y ∈ E ∪ Z) :
    p ∈ interior E ∨ p ∈ interior Z := by
  by_contra! k
  obtain ⟨U,hu,g,hg,zg⟩ := separate a k.1
  obtain ⟨V,hv,f,hf,zf⟩ := separate t k.2
  obtain ⟨W,hw,o,pw⟩ := mem_nhds_iff.mp h
  let L := U ⊓ V ⊓ (⟨W,o⟩ : Opens Y)
  have i : L ≤ U := inf_le_left.trans inf_le_left
  have j : L ≤ V := inf_le_left.trans inf_le_right
  have l : p ∈ L := ⟨⟨hu,hv⟩,pw⟩
  have r : ρ B.R i g * ρ B.R j f = 0 := by
    apply B.ext
    intro x
    rw [map_mul,map_zero,B.res,B.res]
    rcases hw x.property.2 with e | e
    · rw [zg _ e,zero_mul]
    · rw [zf _ e,mul_zero]
  let _ := StalkRing.ring (unthick B) p
  let _ : IsDomain (stalk B.R p) := d
  apply mul_ne_zero hg hf
  rw [← StalkRing.restrict B.R i l,← StalkRing.restrict B.R j l,← map_mul,r,map_zero]
end Oka.Grauert.Variation
