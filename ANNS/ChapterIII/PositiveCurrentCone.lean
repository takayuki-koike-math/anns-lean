module

public import ANNS.ChapterIII.AbsoluteDivisorialSum

/-! # ANNS III.2.103. Addition, nonnegative scaling and finite partial sums of closed positive currents -/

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

theorem positive_zero (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space) (hn : 0 < n) :
    Positive h a C K 0 := by
  have hz : ∀ k,Closed h a C K k 0 := by
    intro k
    cases k with
    | zero => exact True.intro
    | succ k =>
      let := h.hausdorff
      let := a.charted
      let := a.real ∞
      exact fun d ↦ map_zero _
  exact ⟨hz _,⟨by omega,fun _ _ _ _ _ _ ↦ rfl⟩,fun _ _ ↦ le_rfl⟩

theorem Positive.add (hu : Positive h a C K U₀) (hv : Positive h a C K V₀) :
    Positive h a C K (U₀+V₀) := by
  have hc := hu.closed.sub_smul hv.closed (-1)
  have hp := pure_sub_smul hu hv (-1)
  rw [neg_smul (1:ℂ) V₀,one_smul ℂ V₀,sub_neg_eq_add] at hc hp
  exact ⟨hc,hp,fun f hf ↦ add_nonneg (hu.positive f hf) (hv.positive f hf)⟩

theorem Positive.scale (hu : Positive h a C K U₀) {r : ℝ} (hr : 0 ≤ r) :
    Positive h a C K ((r:ℂ) • U₀) := by
  have hn := hu.pure.1
  have hz := positive_zero h a C K (by omega)
  have hc := hz.closed.sub_smul hu.closed (-(r:ℂ))
  have hp := pure_sub_smul hz hu (-(r:ℂ))
  rw [neg_smul (r:ℂ) U₀,sub_neg_eq_add,zero_add] at hc hp
  refine ⟨hc,hp,?_⟩
  intro f hf
  rw [smul_apply,smul_eq_mul]
  exact mul_nonneg ((Positivity.nonneg_iff_coeff _).mpr ⟨r,hr,rfl⟩) (hu.positive f hf)

theorem positive_sum (hn : 0 < n) (hf : Terms h a C K F) (hw : ∀ P,0 ≤ w P)
    (J : Finset (Component R)) : Positive h a C K (partialSum F w J) := by
  induction J using Finset.induction_on with
  | empty => rw [partialSum,Finset.sum_empty]; exact positive_zero h a C K hn
  | @insert P J hp ih =>
    rw [partialSum,Finset.sum_insert hp]
    exact ((positive_integral hn (hf P)).scale (hw P)).add ih

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
