module

public import ANNS.ChapterIII.MassInCharts
public import ANNS.ChapterIII.FrameInOverlap

/-! # ANNS III.2.100. Coordinate invariance of integrability along the full regular locus with compact tests through singularities -/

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

variable {s b}

theorem Overlap.symm (H : Overlap h a q q' U V) : Overlap h a q' q V U :=
  ⟨H.into,H.domain,H.transition.symm⟩

theorem IntegrableAlong.change_chart (H : Overlap h a q q' U V)
    (hv : s.IntegrableAlong h a b q' V v) (he : EqOn u (v ∘ toChart h a q q') U) :
    s.IntegrableAlong h a b q U u := by
  refine local_mass_iff.mpr fun y E hc hs hf ↦ ?_
  have hs' : E ⊆ s.patch h a b q' y := fun _ hz ↦ H.patch (hs hz) (hf hz)
  have hf' : MapsTo (s.view h a b y q') E V := by
    intro z hz
    rw [← view_change q' (hs hz)]
    exact H.transition.map (hf hz)
  have ha := local_mass_iff.mp hv y E hc hs' hf'
  refine ha.change H.transition.symm hf' rfl (fun _ _ ↦ rfl)
    (fun _ hz ↦ H.symm.plane_change (hs' hz) (hf' hz)) (fun z hz ↦ ?_)
  change u (s.view h a b y q z) = v (s.view h a b y q' z)
  rw [he (hf hz),Function.comp_apply,view_change q' (hs hz)]

theorem integrableAlong_iff (H : Overlap h a q q' U V) (hu : Potential U u)
    (hv : Potential V v) (he : PotentialCurrent.current U u =
      pullCurrent H.transition (PotentialCurrent.current V v)) :
    s.IntegrableAlong h a b q U u ↔ s.IntegrableAlong h a b q' V v := by
  rw [PotentialCurrent.change_chart H.transition hv] at he
  have hd := hv.transport H.transition
  refine ⟨fun h' ↦ ?_,fun h' ↦ (h'.change_chart H (u := v ∘ toChart h a q q') (fun _ _ ↦ rfl)).shift
    ((PotentialCurrent.current_eq hu hd).mp he)⟩
  have hh := h'.shift ((PotentialCurrent.current_eq hd hu).mp he.symm)
  apply hh.change_chart H.symm
  intro z hz
  exact congrArg v (H.transition.right hz).symm

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
