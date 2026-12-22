module

public import ANNS.ChapterIII.RegularTestDifferential

/-! # ANNS III.2.96. Gluing arbitrarily accurate removals of the boundary contribution. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3080000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)
open Bidegree Bidegree.Frame Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable {ι : Type} (t : ι → s.domain.space) {u : ι → s.domain.space → ℝ}
open scoped ComplexOrder BoundedContinuousFunction
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (atPoint HasType PureCurrent PositiveCurrent Weak Strong supportedOn compactSupport
    SmoothScalar mulTest MeasureCoefficients Closed)
variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)

/-- One can make a test form vanish near the indicated set, preserving all
its existing zeros, with arbitrarily small error for the boundary current. -/
def Removes (T : StrongDual ℂ (Test h a C K (k+1))) (D : Set R.space) : Prop :=
  ∀ f : Test h a C K k, ∀ ε : ℝ, 0 < ε →
    ∃ g : Test h a C K k,
      (∀ x, field h a C f.val x = 0 → field h a C g.val x = 0) ∧
      (∀ x ∈ D, ∀ᶠ y in 𝓝 x, field h a C g.val y = 0) ∧
      ‖T (differential h a C K f) - T (differential h a C K g)‖ < ε

namespace Removes

variable {h a C K} {T : StrongDual ℂ (Test h a C K (k+1))} {D E : Set R.space}

theorem empty : Removes h a C K T ∅ := by
  intro f ε hε
  exact ⟨f,fun _ hx => hx,fun _ hx => hx.elim,by simpa using hε⟩

theorem mono (hd : Removes h a C K T D) (he : E ⊆ D) : Removes h a C K T E := by
  intro f ε hε
  obtain ⟨g,hg,hn,hs⟩ := hd f ε hε
  exact ⟨g,hg,fun x hx => hn x (he hx),hs⟩

theorem union (hd : Removes h a C K T D) (he : Removes h a C K T E) :
    Removes h a C K T (D ∪ E) := by
  intro f ε hε
  obtain ⟨g,hg,hn,hs⟩ := hd f (ε/2) (half_pos hε)
  obtain ⟨l,hl,hm,ht⟩ := he g (ε/2) (half_pos hε)
  refine ⟨l,fun x hx => hl x (hg x hx),?_,?_⟩
  · intro x hx
    rcases hx with h | h
    · filter_upwards [hn x h] with y hy using hl y hy
    exact hm x h
  rw [← dist_eq_norm]
  apply (dist_triangle _ (T (differential h a C K g)) _).trans_lt
  rw [dist_eq_norm,dist_eq_norm]
  exact (add_lt_add hs ht).trans_eq (add_halves ε)

theorem compact (hd : IsCompact D)
    (hl : ∀ x ∈ D, ∃ U ∈ 𝓝[D] x, Removes h a C K T U) :
    Removes h a C K T D :=
  hd.induction_on (p := Removes h a C K T) empty
    (fun _ _ h hg => hg.mono h) (fun _ _ h g => h.union g) hl

end Removes

theorem boundary_zero {T : StrongDual ℂ (Test h a C K (k+1))}
    (hr : ∀ D : Compacts R.space, Removes h a C K T ((D : Set R.space) ∩ singularPart R A))
    (hs : ∀ f, Away h a C K A f → T (differential h a C K f) = 0)
    (f : Test h a C K k) :
    T (differential h a C K f) = 0 := by
  let := h.hausdorff
  by_contra hn
  obtain ⟨g,hg,hu,he⟩ := hr (carrier h a C K f) f _ (norm_pos_iff.mpr hn)
  have ha : Away h a C K A g := by
    intro x hx
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    by_cases h' : x ∈ carrier h a C K f
    · exact hu x ⟨h',hx⟩
    filter_upwards [(carrier h a C K f).isCompact.isClosed.isOpen_compl.mem_nhds h']
      with y hy using hg y (Param.field_zero h a C K f hy)
  rw [hs g ha,sub_zero] at he
  exact lt_irrefl _ he

end ANNS.ChapterIII.RegularIntegration
