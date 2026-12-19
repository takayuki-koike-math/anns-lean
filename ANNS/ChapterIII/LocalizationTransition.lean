module

public import ANNS.ChapterIII.LocalizedClosed


/-! # ANNS III.2.103, 118. Restrictions, changes of chart and the factor of two in the row action -/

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



namespace Localized
open ChartScalarReconstruction Bundle ManifoldPullback OrientedAtlasIntegral ManifoldSimplexCurrents
open Bidegree.Frame Bidegree.Frame.Localization
open scoped TensorProduct ComplexConjugate
set_option maxRecDepth 4096

variable (b : R.space) {Ω Ω' : Opens (H n)} (i : Ω ≤ Lelong.domain h a b)

open Bidegree (action pullTest pullCurrent)
open Plurisubharmonic.PotentialCurrent Integration.Lelong
variable {h a C K b} {T₀ : Current h a C K} {d : ℕ}

theorem extend_restrict (j : Ω' ≤ Ω) (η : Tests Ω') :
    extend h a C K b i d (Integration.Restriction.push j η) =
      extend h a C K b (j.trans i) d η :=
  (eq_extend i ((realizes (C := C) (K := K) (d := d) (j.trans i) η).push j)).symm

theorem read_restrict {S : CoeffCurrent Ω} (he : action Ω S = read h a C K b i T₀)
    (j : Ω' ≤ Ω) :
    action Ω' (restrict j S) = read h a C K b (j.trans i) T₀ := by
  apply LinearMap.ext
  intro η
  rw [Integration.Restriction.restrict_action,he]
  change ((2:ℂ)^n)⁻¹ * T₀ (extend h a C K b i _ _) =
    ((2:ℂ)^n)⁻¹ * T₀ (extend h a C K b _ _ _)
  rw [extend_restrict]

variable {b' : R.space} (j : Ω' ≤ Lelong.domain h a b')

theorem extend_transport (H : Overlap h a b b' Ω Ω') (η : Tests Ω) :
    extend h a C K b i d η = extend h a C K b' j d (pullTest H.transition.symm η) :=
  eq_extend j ((realizes i η).transport H)

theorem read_transport (H : Overlap h a b b' Ω Ω') {S : CoeffCurrent Ω'}
    (he : action Ω' S = read h a C K b' j T₀) :
    action Ω (pullCurrent H.transition S) = read h a C K b i T₀ := by
  apply LinearMap.ext
  intro η
  rw [Bidegree.pullCurrent_action,he]
  change ((2:ℂ)^n)⁻¹ * T₀ (extend h a C K b' j _ _) =
    ((2:ℂ)^n)⁻¹ * T₀ (extend h a C K b i _ _)
  rw [extend_transport i j H]

theorem horizontal_test (β : H n ≃L[ℂ] ℂ × H (n-1)) (φ : Bidegree.Test Ω)
    {g : FormTest h a C K} (hg : Horizontal h a C K b (proj β) φ g) :
    g = ((2:ℂ)^(n-1))⁻¹ •
      extend h a C K b i ((n-1)*2) (φ ⊗ₜ[ℂ] Bidegree.test (projRows β)) := by
  apply test_ext h a C K b
  · intro y hy
    rw [map_smul,extend_off _ _ _ _ _ _ _ _ hy]
    refine (atPoint_zero h a C (hg.off _ hy)).trans ?_
    apply ContinuousAlternatingMap.ext
    intro v
    exact (mul_zero _).symm
  intro z hz
  rw [map_smul,extend_on _ _ _ _ _ _ _ _ hz,realTest_tmul]
  refine (hg.on_chart z hz).trans ?_
  unfold horizontal projRows
  exact smul_comm _ _ _

theorem displays (hn : 0 < n) {u : H n → WithBot ℝ} (hp : Potential Ω u)
    (he : action Ω (current Ω u) = read h a C K b i T₀) : Displays h a C K T₀ b Ω u := by
  refine ⟨i,hp,?_⟩
  intro β φ g hg
  rw [horizontal_test i β φ hg,map_smul,rowAction,rowTest_const,he]
  change ((2:ℂ)^(n-1))⁻¹ * T₀ (extend h a C K b i _ _) =
    2 * (((2:ℂ)^n)⁻¹ * T₀ (extend h a C K b i _ _))
  rw [show (2:ℂ)^n = (2:ℂ)^(n-1) * 2 from by
    rw [← pow_succ,Nat.sub_add_cancel hn]]
  field_simp

end Localized

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
