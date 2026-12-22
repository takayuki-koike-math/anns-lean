module

public import ANNS.ChapterIII.RestrictionWithoutResolution
public import ANNS.ChapterIII.CurrentCoordinates

/-! # ANNS III.2.100. Singular restriction from the analytic subset and the positive current alone. -/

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

namespace Direct

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)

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
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Series p n}
    {T : Field (Current D) n}

open Atlas.Potential
variable {P P' : Data h.chart.atlas} {w w' : R.space} {L O : Opens R.space}
    {y : R.space} {B : Global h.chart.atlas}


/-- A restriction is represented in every potential chart and agrees with
the ordinary pullback on the regular part. All overlaps may involve different
representatives of the same current. -/
def Restricts (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (A : Set R.space) (p : ℕ) (B : Global h.chart.atlas)
    (T₀ : StrongDual ℂ (Tests h a (p*2))) : Prop :=
  IsIntegral h a (centers h a) (exhaustion h a) A p T₀ ∧
    ∀ P : Data h.chart.atlas,P.toGlobal = B →
      ∃ M : ∀ x,WedgePatch h a (centers h a) (exhaustion h a) T₀ P x,
        (∀ x,ClosedRestriction p (M x).form ∧ (M x).HasMass A ∧ (M x).Agrees A) ∧
        ∀ P' : Data h.chart.atlas, P'.toGlobal = B →
          ∀ x y (N : WedgePatch h a (centers h a) (exhaustion h a) T₀ P' y),
            CompatiblePatches (M x) N

/-- III.2.100 on a pure ambient component. Uniqueness here concerns the
integration current. Compatibility in Restricts concerns the local wedges. -/
theorem remark_2_100 (ha : AnalyticSubset R A)
    (hd : ∀ z,localDim (subspace R A) z = p) (hp : 0 < p) (hle : p ≤ n)
    (hm : AdmissibleAlong h a A p B) :
    ∃! T₀ : StrongDual ℂ (Tests h a (p*2)),Restricts h a A p B T₀ := by
  obtain ⟨T₀,ht,hu⟩ := theorem_2_96_direct h a (centers h a) (exhaustion h a) ha hd hle
  exact ⟨T₀,⟨ht,fun _ he => restriction_2_100_full ht hp hm he⟩,fun _ hT => hu _ hT.1⟩

end Direct

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
