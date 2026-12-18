module

public import Oka.HyperProperFamily

/-! Uniform upper bounds over compact subsets of the base assuming properness only on the total support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
open scoped Topology
universe w
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable {K L : DerivedCategory.Plus (SheafOfModules.{0} R)}
variable {Y : Type} [TopologicalSpace Y] {f : TopCat.of X ⟶ TopCat.of Y}

theorem proper_of_compact [T2Space Y] (c : (compactFamily X).onLocal R K) :
    (properFamily f).onLocal R K := by
  let _ : CompactSpace (totalSupport K) := isCompact_iff_compactSpace.mp c.2
  exact ⟨c.1,(f.hom.continuous.comp continuous_subtypeVal).isProperMap⟩

theorem proper_of_local (p : IsProperMap f) (h : locallyBounded R K) :
    (properFamily f).onLocal R K :=
  ⟨h,p.restrict (total_closed K h)⟩

theorem proper_near (p : (properFamily f).onLocal R K) {E : Set Y} (e : IsCompact E) :
    ∃ V : Opens Y, E ⊆ V ∧ ∃ u : ℤ, upperOn K u (pre f V) := by
  let g : totalSupport K → Y := fun x => f x.val
  have a : IsProperMap g := p.2
  obtain ⟨D,i,u,b⟩ := local_compact K p.1
    ((a.isCompact_preimage e).image continuous_subtypeVal)
  let Z := (Subtype.val : totalSupport K → X) ⁻¹' (D : Set X)ᶜ
  have t : IsClosed (g '' Z) :=
    a.isClosedMap _ (D.isOpen.isClosed_compl.preimage continuous_subtypeVal)
  let V : Opens Y := ⟨(g '' Z)ᶜ,t.isOpen_compl⟩
  refine ⟨V,?_,u,fun n h => zeroOn_iff.mpr ?_⟩
  · rintro _ v ⟨x,hx,rfl⟩
    exact hx (i ⟨x,v,rfl⟩)
  · intro x v k
    have z : x ∈ totalSupport K := each_support K n k
    have w : x ∉ D := fun r => zeroOn_iff.mp (b n h) r k
    exact v ⟨⟨x,z⟩,w,rfl⟩
end Oka.Grauert.Hyper
