module

public import ANNS.ChapterIII.LocalLogSingularities
public import ANNS.ChapterIII.ResidualLevels

/-! # ANNS III.2.104. Analyticity at every real threshold for local logarithmic models modulo bounded functions -/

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

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {s : ι → Sections R.space U} {v : ι → R.space → ℂ}


open Siu Branches Atlas.Potential
variable {P : Data h.chart.atlas} {S₀ : Global h.chart.atlas} {r b : ℝ}

variable [NeZero n]

theorem AnalyticSingularities.levels (ha : AnalyticSingularities h S₀)
    (a : h.chart.atlas.Pure n) : AnalyticLevels R (currentNumber S₀) := by
  intro c _
  apply analytic_all.mpr
  intro x
  obtain ⟨P,rfl,U,m,s,v,r,hs,hc⟩ := ha x
  have hr : 0 < 2*Real.pi*r := mul_pos (by positivity) hc.factor
  apply local_orderMin (h := h) a hs hc.center ⌈c / (2*Real.pi*r)⌉₊
  intro y
  rw [mem_ofPred_eq,hc.current_number hs a y.property,← div_le_iff₀' hr,← Nat.ceil_le]
  have he := (min_finite h (s := s) y.property).mpr (hc.nonzero hs y.property)
  rw [← Nat.cast_le (α := ℕ∞),ENat.natCast_toNat he]

theorem AnalyticSingularities.primes (ha : AnalyticSingularities h S₀)
    (a : h.chart.atlas.Pure n) (P : Component R) :
    Generic R P (fun x ↦ currentNumber S₀ x = divisorial h S₀ P) :=
  generic_weight (example_2_31_i h) (number_nonneg a (NeZero.pos n) S₀) (ha.levels a) P

theorem AnalyticSingularities.residual (ha : AnalyticSingularities h S₀)
    (a : h.chart.atlas.Pure n) :
    Residual h S₀ n ↔ ∀ P,divisorial h S₀ P = 0 :=
  ⟨fun hr ↦ hr.zero a (NeZero.pos n),residual_of_zero h a (NeZero.pos n) (ha.levels a)⟩

omit [NeZero n] in
theorem of_functions (a : h.chart.atlas.Pure n)
    {s : Fin m → Sections R.space ⊤} {v : Fin m → R.space → ℂ}
    (hs : SystemValues (R := R) s v) (hn : SystemRegular (R := R) s) :
    AnalyticSingularities h (currentOfSystem h a hs hn) := by
  intro x
  refine ⟨ofFunction ((hs.valid (h := h) a hn).scale PotentialCurrent.factor_pos),rfl,
    ⊤,m,s,v,PotentialCurrent.factor,hs,trivial,le_rfl,PotentialCurrent.factor_pos,0,?_⟩
  intro y _
  rw [WithBot.coe_zero,add_zero,add_zero]
  exact ⟨le_rfl,le_rfl⟩

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
