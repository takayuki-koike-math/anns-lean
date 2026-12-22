module

public import ANNS.ChapterIII.CupFundamentalUniqueness

/-! # Integral orientation in terms of positive local simplices

The normalization by integration is equivalent to agreement, at each point,
with a positively oriented embedded local simplex modulo boundaries and chains
avoiding the point. Agreement on any compact subset of the interior also
holds after forgetting the chart condition.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


open ChartedSubdivision SubcomplexChains TopParameters
namespace LocalChains

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b) {x : M} {U K : Set M}
    {o : ℤ} {s : ModelSpace p → M}

/-- The local chart simplex is used with its prescribed Jacobian sign. -/
theorem signed_normal (hs : Signed A s o) (ho : o = 1 ∨ o = -1)
    (hi : InjOn s (simplex p)) (hu : IsOpen U) (hx : x ∈ U)
    (he : U ⊆ s '' interior (simplex p)) :
    NormalAt g x (o • generator (simplexOf hs)) := by
  refine ⟨U,hu,hx,fun α hα => ?_⟩
  rw [map_zsmul,periodEv,ev_gen]
  exact hs.integral_of_carried g ho hi he hα

/-- Every normalized cycle has the prescribed local class on the whole of
any compact subset of the open region covered by one embedded interior. -/
theorem signed_class (e : 2*n = p) {z : C A p} (hz : NoBoundary z)
    (hn : ∀ α : ScalarForm A, Hodge.integral g α = periodEv p α z)
    (hs : Signed A s o) (ho : o = 1 ∨ o = -1) (hi : InjOn s (simplex p))
    (hu : IsOpen U) (he : U ⊆ s '' interior (simplex p))
    (hk : IsCompact K) (hk' : K ⊆ U) :
    z - o • generator (simplexOf hs) ∈ nullRel A K p := by
  apply detect_points b e hk
  intro x hx
  have h₁ : NormalAt g x z := ⟨univ,isOpen_univ,trivial,fun α _ => hn α⟩
  have h₂ := signed_normal g hs ho hi hu (hk' hx) he
  cases p with
  | zero => exact zero_point g e h₁ h₂
  | succ p =>
    apply normal_unique g e (rel_iff.mpr (by rw [hz p rfl]; exact zero_mem _)) _ h₁ h₂
    rw [rel_iff,map_zsmul]
    apply loc_zsmul
    change ((integerComplex (Space A)).d (p+1) p).hom
      (SimplicialChains.generator (Space A) (simplexOf hs)) ∈ loc A {x}ᶜ p
    rw [SimplicialChains.boundary_generator]
    apply Submodule.sum_mem
    intro i _
    exact loc_zsmul _ (gen_loc (s:=(Space A).δ i (simplexOf hs))
      (hs.faces_avoid hi ((singleton_subset_iff.mpr (hk' hx)).trans he) i))

/-- This condition uses only chain relations and the complex orientation. -/
def LocallyPositive (z : C A p) : Prop :=
  ∀ x : M, ∃ (s : ModelSpace p → M) (hs : Signed A s 1),
    InjOn s (simplex p) ∧ IsOpen (s '' interior (simplex p)) ∧
    x ∈ s '' interior (simplex p) ∧ z - generator (simplexOf hs) ∈ nullRel A {x} p

theorem integral_iff_locallyPositive {z : C A (2*n)} (hz : NoBoundary z) :
    (∀ α : ScalarForm A, Hodge.integral g α = periodEv (2*n) α z) ↔ LocallyPositive z := by
  constructor
  · intro hn x
    obtain ⟨s,hs,hi,hu,hx,_⟩ := local_simplex_within b x isOpen_univ (mem_univ _)
    refine ⟨s,hs,hi,hu,hx,?_⟩
    simpa only [one_zsmul] using signed_class g rfl hz hn hs (Or.inl rfl) hi hu
      Subset.rfl isCompact_singleton (singleton_subset_iff.mpr hx)
  · intro h
    apply global_integral g
    intro x
    obtain ⟨s,hs,hi,hu,hx,he⟩ := h x
    have ht := signed_normal g hs (Or.inl rfl) hi hu hx Subset.rfl
    rw [one_zsmul] at ht
    exact normal_congr g rfl ht he

end LocalChains

open LocalChains
variable [T2Space M] [CompactSpace M] {b : A.Pure n}

theorem IntegralCycle.locallyPositive (R : IntegralCycle b) : LocallyPositive R.z := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  exact (integral_iff_locallyPositive g R.closed).mp (R.integral g)

/-- In ordinary integer singular chains, the difference from the signed
simplex is a boundary plus a chain supported in the complement of K. -/
theorem IntegralCycle.local_orientation (R : IntegralCycle b)
    {s : ModelSpace (2*n) → M} {o : ℤ} {U K : Set M}
    (hs : Signed A s o) (ho : o = 1 ∨ o = -1) (hi : InjOn s (simplex (2*n)))
    (hu : IsOpen U) (he : U ⊆ s '' interior (simplex (2*n)))
    (hk : IsCompact K) (hk' : K ⊆ U) :
    ∃ v : Chain (singular M) (2*n+1),
      singularChain R.z - o • generator (TopParameters.ordinary hs) -
        ((integerComplex (singular M)).d (2*n+1) (2*n)).hom v ∈
          chains (SmallSingular.inSubset M Kᶜ) (2*n) := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  obtain ⟨v,hv⟩ := null_iff.mp
    (signed_class g rfl R.closed (R.integral g) hs ho hi hu he hk hk')
  refine ⟨singularChain v,?_⟩
  have h := (inclusion_mem_preimage_iff (charted A) (SmallSingular.inSubset M Kᶜ) _ _).mp hv
  have hgen : ((inclusion (charted A)).f (2*n)).hom (generator (simplexOf hs)) =
      generator (TopParameters.ordinary hs) :=
    SimplicialChains.pushforward_generator (charted A).ι _ (simplexOf hs)
  unfold LocalChains.d at h
  rw [map_sub,map_sub,map_zsmul,hgen,inclusion_boundary] at h
  exact h

end ANNS.ChapterIII.IntersectionCup
