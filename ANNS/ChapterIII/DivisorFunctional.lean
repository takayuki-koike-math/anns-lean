module

public import ANNS.ChapterIII.DivisorPointwiseSum

/-! # ANNS III.2.98. Local finiteness gives continuity in the LF topology and additivity in the test -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

namespace DivisorCurrent

open Weil (Divisor Component Effective meeting on_compact)
open ManifoldExteriorDerivative
open scoped BoundedContinuousFunction

namespace Family

variable {h a C K} (F : Family h a C K k) (D : Divisor R)

def pairingLM : Test h a C K k →ₗ[ℂ] ℂ where
  toFun := F.pairing D
  map_add' f g := by
    apply (F.hasSum D (f+g)).unique
    have he : F.summand D (f+g) = F.summand D f + F.summand D g := by
      funext P
      rw [Pi.add_apply,summand,summand,summand,map_add,mul_add]
    rw [he]
    exact (F.hasSum D f).add (F.hasSum D g)
  map_smul' r f := by
    apply (F.hasSum D (r • f)).unique
    have he : F.summand D (r • f) = fun P ↦ r * F.summand D f P := by
      funext P
      rw [summand,summand,map_smul,smul_eq_mul,mul_left_comm]
    rw [he]
    exact (F.hasSum D f).mul_left r

theorem continuous : Continuous (F.pairingLM D) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let V := C.formCover (Fin k)
  apply (V.testSpace_continuous_iff K (F.pairingLM D)).mpr
  intro j
  let G := fun (P : Component R) (f : V.supported (K j)) ↦ F.summand D (V.stageInclusion K j f) P
  have hc (P : Component R) : Continuous (G P) :=
    continuous_const.mul ((F.term P).continuous.comp (V.stageInclusion K j).continuous)
  apply (continuous_finsetSum (on_compact D (K.isCompact j)).toFinset (fun P _ ↦ hc P)).congr
  intro f
  exact (F.sum_on D (V.stageInclusion K j f) (K.isCompact j)
    ((V.mem_supported_iff (K.isCompact j).isClosed f.val).mp f.property)).symm

def total : StrongDual ℂ (Test h a C K k) :=
  ⟨F.pairingLM D,F.continuous D⟩

theorem total_apply (f : Test h a C K k) :
    F.total D f = ∑' P : Component R,(D.val P : ℂ) * F.term P f := rfl

theorem finite_sum (f : Test h a C K k) (hc : IsCompact A) (hf : supp h a C f.val ⊆ A) :
    F.total D f = ∑ P ∈ (on_compact D hc).toFinset,(D.val P : ℂ) * F.term P f :=
  F.sum_on D f hc hf

end Family

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
