module

public import ANNS.ChapterIII.PrimeSliceSum
public import ANNS.ChapterIII.PrimeLineLog

/-! # ANNS III.2.103. Local Lelong–Poincaré on a prime, without a global defining function -/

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

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

open Atlas.Potential
variable {P : Component R} {u : R.space → ℂ} {Ω : Opens (H n)}


variable (β : H n ≃L[ℂ] ℂ × H (n-1))
    {y : Model (n-1)} {t : ℂ} {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

open Bidegree.MeasureCoefficients Hypersurface OneOne

theorem Cuts.projection_log (hu : Cuts h P U u) (ht : IsIntegral h a C K P.val (n-1) T₀)
    (φ : Bidegree.Test (region ⟨n,a.coord q⟩ U))
    {g : Test h a C K ((n-1)*2)} (hg : Horizontal h a C K q (proj β) φ g) :
    ((factor β : ℝ) : ℂ) *
      Positivity.value (matrixOf (entries (Bidegree.regular volume (region ⟨n,a.coord q⟩ U)
        (lift (realValue (Poles.single ∘ (u ∘ (a.coord q).symm)))))) φ) (dir β) =
      (Real.pi:ℂ) * T₀ g := by
  have hi : LocallyIntegrableOn (lift (realValue (Poles.single ∘ (u ∘ (a.coord q).symm))))
      (region ⟨n,a.coord q⟩ U) volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp (((hu.valid a).local (a.admitted q)).integrable)
  rw [entry_value,Bidegree.regular_apply volume hi,
    ← fubini β (Bidegree.regular_integrable volume hi (contractTest (dir β) φ)),
    hu.slice_integral β ht φ hg,← integral_const_mul,← real_log_eq]
  apply integral_congr_ae
  filter_upwards [clean_ae ht q (proj β)] with y hy
  simpa only [Complex.real_smul,Hypersurface.lift] using hu.line_log β hy φ

theorem Cuts.displays (hu : Cuts h P U u) (ht : IsIntegral h a C K P.val (n-1) T₀)
    (q : R.space) :
    Siu.Displays h a C K T₀ q (region ⟨n,a.coord q⟩ U)
      (scale PotentialCurrent.factor ∘ (Poles.single ∘ (u ∘ (a.coord q).symm))) := by
  have hp : PotentialCurrent.Potential (region ⟨n,a.coord q⟩ U)
      (Poles.single ∘ (u ∘ (a.coord q).symm)) := (hu.valid a).local (a.admitted q)
  refine ⟨fun _ hz ↦ hz.1,hp.scaled PotentialCurrent.factor_pos,?_⟩
  intro β φ g hg
  obtain ⟨b⟩ := projection_exists β
  rw [← PotentialCurrent.ddc_potential hp,Lelong.ddc,ddc_current,rowAction_smul,
    rowAction_matrix β b,hu.projection_log β ht φ hg]
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
