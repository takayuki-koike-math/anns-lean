module

public import ANNS.ChapterIII.RealRowAction
public import ANNS.ChapterIII.IntegratedSliceTrace
public import ANNS.ChapterIII.CoefficientOnSlices

/-! # ANNS III.2.103. Local nonnegativity of the difference on every constant horizontal row -/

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

open Plurisubharmonic Plurisubharmonic.Representation Integration.Lelong
open MeasureTheory

def RowPositive (T : Current h a C K) (q : R.space) (Ω : Opens (H n)) : Prop :=
  ∀ (β : H n ≃L[ℂ] ℂ × H (n-1)) (φ : RTest Ω), (∀ z,0 ≤ φ z) →
    ∀ g : FormTest h a C K,Horizontal h a C K q (proj β) (complexify Ω φ) g → 0 ≤ T g

def LocallyRowPositive (T : Current h a C K) : Prop :=
  ∀ x : R.space,∃ V : Opens R.space,x ∈ V ∧ RowPositive h a C K T x (region ⟨n,a.coord x⟩ V)


variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}

variable {q : R.space} {Ω : Opens (H n)} {v : H n → WithBot ℝ} {f : H n → ℂ}

theorem row_difference (hv : Displays h a C K U₀ q Ω v)
    (hw : Displays h a C K W₀ q Ω (scale PotentialCurrent.factor ∘ (Poles.single ∘ f)))
    (hf : AnalyticOnNhd ℂ f Ω) (hl : PotentialCurrent.Potential Ω (Poles.single ∘ f))
    (hc : 0 ≤ c) (he : ∀ β : H n ≃L[ℂ] ℂ × H (n-1),∀ᵐ y ∂volume,
      Enough β Ω f v (c * PotentialCurrent.factor) y) :
    RowPositive h a C K (U₀ - (c:ℂ) • W₀) q Ω := by
  intro β φ hφ g hg
  have hi := removed_trace β hv.potential hf hl (mul_nonneg hc PotentialCurrent.factor_pos.le)
    (he β) φ hφ
  rw [real_log_eq] at hi
  rw [sub_apply,smul_apply,smul_eq_mul,hv.action β _ _ hg,hw.action β _ _ hg,
    PotentialCurrent.current_scaled hl PotentialCurrent.factor_pos,rowAction_smul,
    row_trace β hv.potential,row_trace β hl]
  have hx : 0 ≤ (Lelong.factor β : ℝ) := (Lelong.factor_pos β).le
  rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.zero_le_real]
  linarith only [mul_le_mul_of_nonneg_left hi hx]

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
