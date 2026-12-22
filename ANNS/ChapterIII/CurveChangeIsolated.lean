module

public import ANNS.ChapterIII.CurveChangeDisk

/-! # ANNS III.2.142. The exceptional set of a modification from a smooth curve is discrete -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Atlas
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    (a : A.Pure 1) (x : X) {y : X}

include a in
theorem isolated_zero {f : X → ℂ} (hf : A.Good f x) :
    (∀ᶠ y in 𝓝 x,f y = 0) ∨ (∀ᶠ y in 𝓝[≠] x,f y ≠ 0) := by
  let d := disk a x
  have h := (disk_good a x (here a x)).mp hf
  rcases h.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    filter_upwards [(d.continuousAt (here a x)).eventually h,d.eventually_left_inverse
      (here a x)] with y hy he
    exact (congrArg f he.symm).trans hy
  right
  filter_upwards [(disk_punctured (e:=d) (here a x)).eventually h,
    (d.eventually_left_inverse (here a x)).filter_mono nhdsWithin_le_nhds] with y hy he
  exact fun hz => hy ((congrArg f he).trans hz)

include a in
theorem isolated {D : Set X} (ha : A.AnalyticSubset D) (hd : Dense Dᶜ) :
    ∀ᶠ y in 𝓝[≠] x,y ∉ D := by
  obtain ⟨U,hx,m,s,he⟩ := Atlas.definition_2_27.mp ha x
  have hn : ∃ i, ¬ ∀ᶠ y in 𝓝 x,Atlas.extend (s i) y = 0 := by
    by_contra hh
    push Not at hh
    have ht : D ∈ 𝓝 x := by
      have hq : ∀ᶠ y in 𝓝 x,∀ i,Atlas.extend (s i) y = 0 :=
        eventually_all.mpr hh
      filter_upwards [U.isOpen.mem_nhds hx,hq] with y hy h
      exact (he ⟨y,hy⟩).mpr fun i => (Atlas.extend_eq (s i) ⟨y,hy⟩).symm.trans (h i)
    obtain ⟨y,hy,hn⟩ := mem_closure_iff_nhds.mp (hd x) D ht
    exact hn hy
  obtain ⟨i,hi⟩ := hn
  have hne := (isolated_zero a x (Atlas.extend_good (s i) hx)).resolve_left hi
  filter_upwards [hne,mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hx)] with y hy hu
  exact fun hz => hy ((Atlas.extend_eq (s i) ⟨y,hu⟩).trans ((he ⟨y,hu⟩).mp hz i))

theorem good_punctured (s : Source R Z) (b : s.smooth.chart.atlas.Pure 1) (p : s.domain.space) :
    ∀ᶠ y in 𝓝[≠] p,y ∈ s.good :=
  isolated b p (analytic_atlas s.smooth (analytic_preimage s.modification.analytic s.map))
    s.modification.dense

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange