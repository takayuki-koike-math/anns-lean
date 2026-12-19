module

public import ANNS.ChapterIII.NonnegativeChartTest

/-! # ANNS III.2.103. Constant positive row forms and the real volume normalization -/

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

open Plurisubharmonic.Representation Integration.Lelong
open Bidegree (StrongAt)
open Bidegree.Frame


variable {h a C K} {q : R.space} {f g : FormTest h a C K}
    {u v : H n → FormValue n} {T₀ : Current h a C K} {Ω : Opens (H n)}

theorem RowPositive.simple (hr : RowPositive h a C K T₀ q Ω) (hn : 0 < n)
    (hi : Ω ≤ domain h a q)
    (φ : RTest Ω) (hp : ∀ z,0 ≤ φ z)
    (M : Matrix (Fin (n-1)) (Fin n) ℂ) (t : ℝ) (ht : 0 ≤ t) :
    Accepted h a C K T₀ q
      (fun z ↦ φ z • (t:ℂ) • realize ((n-1)*2) (Bidegree.test M)) := by
  rcases row_or_zero hn M with he|⟨β,rfl⟩
  · rw [he,map_zero]
    have hh : (fun z ↦ φ z • (t:ℂ) • (0 : FormValue n)) = 0 := by
      funext z
      apply ContinuousAlternatingMap.ext
      intro w
      change φ z • ((t:ℂ) * 0) = (0:ℂ)
      rw [mul_zero,smul_zero]
    rw [hh]
    exact Accepted.zero _ _
  let ψ : RTest Ω := (t * (2:ℝ)^(n-1)) • φ
  have hw (z) : 0 ≤ ψ z := mul_nonneg (mul_nonneg ht (by positivity)) (hp z)
  let η := complexify Ω ψ
  obtain ⟨f,hf⟩ := horizontal_exists h a C K q (proj β) (split_proj β)
    η η.contDiff (η.tsupport_subset.trans hi) η.hasCompactSupport
  refine ⟨f,⟨fun x hx ↦ atPoint_zero h a C (hf.off _ hx),?_⟩,hr β ψ hw f hf⟩
  intro z hz
  refine (hf.on_chart _ hz).trans ?_
  have hη : η z = ((t * (2:ℝ)^(n-1) * φ z : ℝ) : ℂ) := rfl
  apply ContinuousAlternatingMap.ext
  intro w
  rw [hη,horizontal,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,Complex.real_smul]
  simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,projRows]
  field_simp

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
