module

public import Oka.SmoothCurveGerms
public import Oka.VariationInterior

/-! An analytic set with dense complement is locally finite on a curve. No coordinate on the whole curve or choice of irreducible component is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SmoothCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence LocalBase
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {Z : Set Y}
variable (b : Atlas B) (P : LocalBase.Family (unthick B)) (n : ∀ y, (P.equations y).list.length = 1)

include b n

theorem isolated (a : AnalyticSubset B Z) (h : p ∉ interior Z) :
    ∀ᶠ y in 𝓝 p, y ∈ Z → y = p := by
  obtain ⟨V,hv,g,hg,m⟩ := Variation.separate a h
  obtain ⟨U,hu,I,_,s,e⟩ := b.equations_point p
  have v (i : I) := vanishing P n g (s i) hv hu hg ((e ⟨p,hu⟩).mp rfl i) b
  filter_upwards [eventually_all.mpr v,V.isOpen.mem_nhds hv,U.isOpen.mem_nhds hu] with y t hy hz k
  exact (e ⟨y,hz⟩).mpr (fun i => t i hy hz (m _ k))

theorem locally_finite (a : AnalyticSubset B Z) (h : Dense Zᶜ) (p : Y) :
    ∀ᶠ y in 𝓝 p, y ∈ Z → y = p := by
  apply isolated b P n a
  have t := h p
  rwa [closure_compl] at t

theorem discrete (a : AnalyticSubset B Z) (h : Dense Zᶜ) : _root_.IsDiscrete Z := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨V,t,o,hv⟩ := mem_nhds_iff.mp (locally_finite b P n a h p)
  exact ⟨V,o,Set.Subset.antisymm (fun _ e => t e.1 e.2) (singleton_subset_iff.mpr ⟨hv,hp⟩)⟩

theorem finite [T2Space Y] (a : AnalyticSubset B Z) (h : Dense Zᶜ)
    {K : Set Y} (k : IsCompact K) : (K ∩ Z).Finite :=
  (k.inter_right a.closed).finite ((discrete b P n a h).mono inter_subset_right)
end Oka.Grauert.SmoothCurve
