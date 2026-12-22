module

public import ANNS.ChapterIII.ChartIntegration

/-! # ANNS III.2.100. The weighted integration current and its restriction are intrinsic for the given potential -/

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

def IsWeighted (U Ω : Opens (H n)) (u : H n → WithBot ℝ) (S : Field (Current Ω) n) : Prop :=
  ∃ (Q : Family p n) (_ : Realizes h a C K q T₀ U Ω Q) (ha : Q.Admissible u),
    S = Q.weighted Ω (Q.mass ha)

def IsWedge (U Ω : Opens (H n)) (u : H n → WithBot ℝ) (S : Field (Current Ω) n) : Prop :=
  ∃ W,IsWeighted h a C K q T₀ U Ω u W ∧ S = Frame.dd W

variable {h a C K q T₀}

theorem IsWeighted.unique (hs : IsWeighted h a C K q T₀ U Ω u S)
    (hs' : IsWeighted h a C K q T₀ U Ω u S') (hd : Descent U u G) : S = S' := by
  obtain ⟨Q,hQ,h₀,rfl⟩ := hs
  obtain ⟨Q',hQ',h₁,rfl⟩ := hs'
  exact Q.weighted_unique (hQ.functional hQ') hQ.sub hd hQ.inside hQ'.inside h₀ h₁

theorem IsWedge.unique (hs : IsWedge h a C K q T₀ U Ω u S)
    (hs' : IsWedge h a C K q T₀ U Ω u S') (hd : Descent U u G) : S = S' := by
  obtain ⟨W,hW,rfl⟩ := hs
  obtain ⟨W',hW',rfl⟩ := hs'
  exact congrArg Frame.dd (hW.unique hW' hd)

theorem IsWedge.change (hs : IsWedge h a C K q T₀ U Ω v S)
    (ht : IsIntegral h a C K A p T₀) (hp : 0 < p) (he : Shift U u v) :
    IsWedge h a C K q T₀ U Ω u S := by
  obtain ⟨_,⟨Q,hQ,h₀,rfl⟩,rfl⟩ := hs
  obtain ⟨hb,hh⟩ := Q.shift (hQ.stokes ht hp) hQ.sub hQ.inside h₀ he
  exact ⟨_,⟨Q,hQ,hb,rfl⟩,hh.symm⟩

theorem IsWedge.independent (hs : IsWedge h a C K q T₀ U Ω v S)
    (ht : IsIntegral h a C K A p T₀) (hp : 0 < p) (hu : Potential U u) (hv : Potential U v)
    (he : PotentialCurrent.current U u = PotentialCurrent.current U v) :
    IsWedge h a C K q T₀ U Ω u S := hs.change ht hp ((PotentialCurrent.current_eq hu hv).mp he)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
