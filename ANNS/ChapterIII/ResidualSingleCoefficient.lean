module

public import ANNS.ChapterIII.FinitePrimeRemoval

/-! # ANNS III.2.103. The maximal coefficient survives all finite subtractions away from its prime -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold

variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}

theorem remove_extra (hl : LocalPotentials h a C K) (hr : SingleRemoval h a C K)
    (hn : 0 < n) (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S)
    (hf : Terms h a C K F) (hw : ∀ P,w P ≤ divisorial h S P)
    {J : Finset (Component R)} (hp : P ∈ J) :
    Positive h a C K (U₀ - partialSum F w J -
      ((divisorial h S P - w P : ℝ):ℂ) • F.term P) := by
  obtain ⟨ht,Z,hz,he⟩ := finite_removal hl hr hn hu hs hf hw (J.erase P)
  have hd := hr _ _ ht hz P _ (hf P)
  rw [← he P (Finset.notMem_erase P J)] at hd
  have hi := sub_insert U₀ F w (Finset.notMem_erase P J)
  rw [Finset.insert_erase hp] at hi
  rw [hi,sub_sub _ ((w P : ℂ) • F.term P),Complex.ofReal_sub,
    sub_smul (divisorial h S P : ℂ) (w P : ℂ) (F.term P),add_sub_cancel]
  exact hd

theorem remove_limit (hl : LocalPotentials h a C K) (hr : SingleRemoval h a C K)
    (hn : 0 < n) (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S)
    (hf : Terms h a C K F) (hw : ∀ P,w P ≤ divisorial h S P)
    (ht : WeakSum F w (U₀ - V₀)) (P : Component R) :
    Positive h a C K (V₀ - ((divisorial h S P - w P : ℝ):ℂ) • F.term P) := by
  let D := ((divisorial h S P - w P : ℝ):ℂ) • F.term P
  apply positive_limit (G := fun J ↦ U₀ - partialSum F w J - D) (l := atTop)
  · intro f
    have he := ((ht.tendsto f).const_sub (U₀ f)).sub_const (D f)
    rw [sub_apply,sub_sub_cancel] at he
    exact he
  filter_upwards [eventually_ge_atTop ({P} : Finset (Component R))] with J hJ
  exact remove_extra hl hr hn hu hs hf hw (hJ (Finset.mem_singleton_self P))

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
