module

public import ANNS.ChapterIII.MassInvariant
public import ANNS.ChapterIII.WeightedTransport

/-! # ANNS III.2.100. Pulling a compact window back between chart domains -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic Plurisubharmonic.PotentialCurrent
variable (T₀ : StrongDual ℂ (Test h a C K (p*2))) {u v : H n → WithBot ℝ}
    {G : ℕ → H n → ℝ} {S S' : Bidegree.Field (Current Ω) n}

open ANNS.ChapterIII.Jacobian
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Family p n}
    {T : Field (Current D) n}

namespace Overlap

def back (ho : Overlap h a q q' Ω D) (V : Opens (H n)) : Opens (H n) :=
  ⟨(Ω : Set (H n)) ∩ toChart h a q q' ⁻¹' (V : Set (H n)),
    ho.transition.forward.continuousOn.isOpen_inter_preimage Ω.isOpen V.isOpen⟩

theorem inside (ho : Overlap h a q q' Ω D) (V : Opens (H n)) :
    ho.back V ≤ Ω := fun _ hz ↦ hz.1

theorem smaller (ho : Overlap h a q q' Ω D) (hi : V ≤ D) :
    Overlap h a q q' (ho.back V) V := by
  have hj := ho.inside V
  refine ⟨fun _ hz ↦ ho.domain (hj hz),fun _ hz ↦ ho.into (hi hz),
    ⟨(ho.back V).isOpen,V.isOpen,ho.transition.forward.mono hj,ho.transition.backward.mono hi,
      fun _ hz ↦ hz.2,?_,fun _ hz ↦ ho.transition.left (hj hz),
      fun _ hz ↦ ho.transition.right (hi hz)⟩⟩
  intro z hz
  exact ⟨ho.transition.symm.map (hi hz),show toChart h a q q' (toChart h a q' q z) ∈ V by
    rw [ho.transition.right (hi hz)]; exact hz⟩

theorem pull_window (ho : Overlap h a q q' Ω D) {E : Opens (H n)}
    (hi : V ≤ D) (W : Window h a q' E V) :
    Nonempty (Window h a q (ho.back E) (ho.back V)) := by
  have hs : W.base ⊆ D := W.outer.trans hi
  have hm := ho.smaller hi
  refine ⟨toChart h a q' q '' W.base, W.compact.image_of_continuousOn
    (ho.transition.backward.continuousOn.mono hs),?_,?_,?_⟩
  · exact fun z hz ↦ ⟨_,W.inner hz.2,ho.transition.left hz.1⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hm.transition.symm.map (W.outer hz)
  rintro _ ⟨z,hz,rfl⟩
  exact (ho.domain (ho.transition.symm.map (hs hz))).1

end Overlap

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
