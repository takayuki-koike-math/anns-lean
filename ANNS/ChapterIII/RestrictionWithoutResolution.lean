module

public import ANNS.ChapterIII.DirectSheetRestriction

/-! # ANNS III.2.100. A single global family of closed positive patches, including its regular-locus formula. -/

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


def WedgePatch.HasMass (M : WedgePatch h a C K T₀ P x) (A : Set R.space) : Prop :=
  IntegrableAlong h a A p x (patchRegion h a x M.domain) (P.function x ∘ (a.coord x).symm)

def WedgePatch.Agrees (M : WedgePatch h a C K T₀ P x) (A : Set R.space) : Prop :=
  ∀ z ∈ regularPart R A, z ∈ M.domain →
    RegularAt h a A p x (patchRegion h a x M.domain) (P.function x ∘ (a.coord x).symm)
      M.form z

theorem WedgePatch.agrees (M : WedgePatch h a C K T₀ P x)
    (h₀ : IsIntegral h a C K A p T₀) (hm : M.HasMass A) : M.Agrees A := by
  intro z hz hl
  obtain ⟨U,hU⟩ := M.formula
  have hu := ((P.valid x).mono M.sub).local (a.admitted x)
  exact regular_2_100 h₀ hU hu hm hz (M.source hl)
    (Atlas.mem_coords (a := ⟨n,a.coord x⟩) (M.source hl) hl)

theorem AlongAt.integrablePatch (h₀ : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (hx : AlongAt h a A p P x) : ∃ M : WedgePatch h a C K T₀ P x,
      M.HasMass A := by
  obtain ⟨L,hl,hi,hm⟩ := hx.representative C K rfl (P.center x)
  have hu := ((P.valid x).mono hi).local (a.admitted x)
  have hz : a.coord x x ∈ patchRegion h a x L :=
    Atlas.mem_coords (a := ⟨n,a.coord x⟩) (a.mem x) hl
  obtain ⟨V,Ω,hz',hi',hv,_,_,_,⟨S,hS,_⟩,hpos⟩ :=
    singular_2_100 h₀ hp hm hu.psh hz hz.1
  obtain ⟨O,ho,hs,ht,rfl⟩ := patch_on_manifold h a (a.mem x) hz' (hi'.trans hv)
  exact ⟨⟨O,ho,hs,ht.trans hi,S,hpos S hS,V,hS⟩,hm.mono (hi'.trans hv)⟩

/-- ANNS III.2.100. Any representative gives mutually compatible closed
positive local currents and the usual formula on the regular part. -/
theorem restriction_2_100_full (h₀ : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (ha : AdmissibleAlong h a A p B) (he : P.toGlobal = B) :
    ∃ M : ∀ x,WedgePatch h a C K T₀ P x,
      (∀ x,ClosedRestriction p (M x).form ∧ (M x).HasMass A ∧ (M x).Agrees A) ∧
      ∀ P' : Data h.chart.atlas, P'.toGlobal = B →
        ∀ x y (N : WedgePatch h a C K T₀ P' y),CompatiblePatches (M x) N := by
  have hx := (admissibleAlong_iff C K he).mp ha
  choose M hM using fun x => (hx x).integrablePatch h₀ hp
  exact ⟨M,fun x => ⟨(M x).positive,hM x,(M x).agrees h₀ (hM x)⟩,
    fun _ he' x _ N => (M x).compatible h₀ hp (he.trans he'.symm) N⟩

end Direct

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
