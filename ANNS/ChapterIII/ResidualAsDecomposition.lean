module

public import ANNS.ChapterIII.SiuExpansion
public import ANNS.ChapterIII.NonsmoothResidual

/-! # ANNS III.2.104. No divisorial summands for isolated poles on a surface -/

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

theorem Residual.decomposition (hr : Residual h S n) (hu : Positive h a C K U₀)
    (hs : Represents h a C K U₀ S) : IsDecomposition h a C K U₀ (0,U₀) := by
  let G : Family h a C K ((n-1)*2) := ⟨fun _ ↦ 0,fun _ _ _ ↦ rfl⟩
  refine ⟨fun _ ↦ le_rfl,⟨G,fun _ hn ↦ (hn rfl).elim,?_⟩,hu,S,hs,hr⟩
  intro f
  simp [term_apply]

namespace PlaneExample

open Lelong.IsolatedPole PlaneCusp Restriction.Axes

theorem local_positive (b : Chart plane.space) (hb : Node.A.manifold.chart.atlas.Admits b) :
    Plurisubharmonic.PotentialCurrent.ClosedPositive (localForm b) :=
  ((valid.scale Plurisubharmonic.PotentialCurrent.factor_pos).local hb).positive

theorem residual_example :
    currentNumber modelCurrent origin = 1 ∧ (∀ z : H 2,z ≠ 0 → currentNumber modelCurrent z = 0) ∧
    Residual Node.A.manifold modelCurrent 2 ∧
    (∀ P : Component plane,divisorial Node.A.manifold modelCurrent P = 0) ∧
    ∀ b : Chart plane.space,Node.A.manifold.chart.atlas.Admits b → origin ∈ b.e.source →
      Plurisubharmonic.PotentialCurrent.ClosedPositive (localForm b) ∧
      ¬ Plurisubharmonic.PotentialCurrent.ContinuousAtCurrent (localForm b) (b.e origin) :=
  ⟨one_origin,fun _ h' ↦ zero_away h',residual,no_divisors,
    fun b hb hx ↦ ⟨local_positive b hb,not_continuous b hb hx⟩⟩

theorem decomposition {C : Centers Node.A.manifold surface} {K : CompactExhaustion plane.space}
    {T : Current Node.A.manifold surface C K} (ht : Positive Node.A.manifold surface C K T)
    (hs : Represents Node.A.manifold surface C K T modelCurrent) :
    IsDecomposition Node.A.manifold surface C K T (0,T) :=
  residual.decomposition ht hs

end PlaneExample

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
