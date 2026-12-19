module

public import ANNS.ChapterIII.LocalSingularWedge

/-! # ANNS III.2.100. Existence and equality on every overlap of a global closed positive restriction along an analytic subset -/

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

open Atlas.Potential
variable {s b} {P P' : Data h.chart.atlas} {w w' : R.space} {L O : Opens R.space}
    {t : Source R A} {c : t.smooth.chart.atlas.Pure p}

variable {y : R.space} {B : Global h.chart.atlas}

def AdmissibleAlong (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (A : Set R.space) (p : ℕ) (B : Global h.chart.atlas) : Prop :=
  ∃ (s : Source R A) (b : s.smooth.chart.atlas.Pure p) (P : Data h.chart.atlas),
    P.toGlobal = B ∧ ∀ x,s.AlongAt h a b P x

theorem admissibleAlong_iff (s : Source R A) (b : s.smooth.chart.atlas.Pure p)
    (he : P.toGlobal = B) :
    AdmissibleAlong h a A p B ↔ ∀ x,s.AlongAt h a b P x := by
  refine ⟨?_,fun h' ↦ ⟨s,b,P,he,h'⟩⟩
  rintro ⟨t,c,P',he',hu⟩ x
  exact (hu x).transport (he'.trans he.symm) s b

def CompatiblePatches (M : WedgePatch h a C K T₀ P x) (N : WedgePatch h a C K T₀ P' y) :
    Prop := ∀ (L : Opens R.space) (hi : L ≤ M.domain) (hj : L ≤ N.domain),
      PotentialCurrent.restrict (region_le ⟨n,a.coord x⟩ hi) M.form =
        pullCurrent (region_overlap h a (q := x) (q' := y) (L := L)
          (fun _ hz ↦ M.source (hi hz)) (fun _ hz ↦ N.source (hj hz))).transition
            (PotentialCurrent.restrict (region_le ⟨n,a.coord y⟩ hj) N.form)

theorem WedgePatch.compatible (h₀ : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (he : P.toGlobal = P'.toGlobal)
    (M : WedgePatch h a C K T₀ P x) (N : WedgePatch h a C K T₀ P' y) :
    CompatiblePatches M N := by
  intro L hi hj
  obtain ⟨_,hm⟩ := M.formula
  obtain ⟨_,hn⟩ := N.formula
  exact global_compatibility h₀ hp he hi hj
    (fun _ hz ↦ M.source (hi hz)) (fun _ hz ↦ N.source (hj hz))
    (hi.trans M.sub) (hj.trans N.sub) hm hn

theorem restriction_2_100 (h₀ : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (ha : AdmissibleAlong h a A p B) (he : P.toGlobal = B) :
    ∃ M : ∀ x,WedgePatch h a C K T₀ P x,
      (∀ x,ClosedRestriction p (M x).form) ∧
      ∀ P' : Data h.chart.atlas, P'.toGlobal = B →
        ∀ x y (N : WedgePatch h a C K T₀ P' y),CompatiblePatches (M x) N := by
  obtain ⟨s,b,_⟩ := h₀.formula
  have hx := (admissibleAlong_iff (a := a) s b he).mp ha
  let M (x : R.space) := Classical.choice ((hx x).patch h₀ hp)
  exact ⟨M,fun x ↦ (M x).positive,fun _ he' x _ N ↦
    (M x).compatible h₀ hp (he.trans he'.symm) N⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
