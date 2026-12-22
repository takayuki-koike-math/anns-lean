module

public import ANNS.ChapterIII.OrderJetLocus
public import ANNS.ChapterIII.SystemGenericValue

/-! # ANNS III.2.104. Analyticity of Lelong levels for systems of holomorphic functions, independently of Siu -/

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
variable {s₀ : ι → Sections R.space ⊤}

theorem order_locus (a : h.chart.atlas.Pure n) (f : Sections R.space ⊤) (k : ℕ) :
    AnalyticSubset R {y | (k:ℕ∞) ≤ pointOrder ((Along.Family.ofSection R f).germ y)} := by
  apply analytic_all.mpr
  intro x
  let z : domain h a x := ⟨a.coord x x,(a.coord x).map_source (a.mem x)⟩
  have hx : (param h a x).val.base z = x := (a.coord x).left_inv (a.mem x)
  have ha := chart_order_analytic (D := domain h a x) (analytic_value h a x f) k
  let B := {y | (k:ℕ∞) ≤ pointOrder ((Along.Family.ofSection R f).germ y)}
  have he (y : domain h a x) : (param h a x).val.base y ∈ B ↔
      (k:ℕ∞) ≤ pointOrder (Oka.germAt (localValue h a x f) y.val (analytic_value h a x f _ y.property)) := by
    obtain ⟨hg,hg'⟩ := in_param (h := h) (a := a) (q := x) (U := ⊤)
      y trivial f (value f) (fun _ ↦ rfl)
    change (k:ℕ∞) ≤ pointOrder (germAt R (x := (param h a x).val.base y)
      (U := ⊤) trivial f) ↔ _
    rw [← pointOrder_equiv ((openStalk (param h a x) y).trans (center y)),hg']
    rfl
  have hl := analytic_at_image (B₀ := B) (param h a x) z (analytic_germ ha z) he
  rw [hx] at hl
  exact hl

omit [Fintype ι] in
theorem orderMin_locus (a : h.chart.atlas.Pure n) (s : ι → Sections R.space ⊤) (k : ℕ) :
    AnalyticSubset R {y | (k:ℕ∞) ≤ orderMin (R := R) (x := y) s trivial} := by
  have he : {y | (k:ℕ∞) ≤ orderMin (R := R) (x := y) s trivial} =
      ⋂ i, {y | (k:ℕ∞) ≤ pointOrder ((Along.Family.ofSection R (s i)).germ y)} := by
    ext y
    simp only [mem_ofPred_eq,mem_iInter,orderMin,le_iInf_iff]
    rfl
  rw [he]
  exact analytic_iInter (example_2_31_i h) _ (fun i ↦ order_locus (h := h) a _ _)

theorem system_levels [NeZero n] (a : h.chart.atlas.Pure n)
    (hs : SystemValues (R := R) s₀ v) (hn : SystemRegular (R := R) s₀) :
    AnalyticLevels R (currentNumber (currentOfSystem h a hs hn)) := by
  intro c _
  have he : {x | c ≤ currentNumber (currentOfSystem h a hs hn) x} =
      {x | (⌈c⌉₊:ℕ∞) ≤ orderMin (R := R) (x := x) s₀ trivial} := by
    ext x
    rw [mem_ofPred_eq,mem_ofPred_eq,system_current_number (h := h),← Nat.ceil_le]
    have hq := (min_finite h (U := ⊤) (x := x) (s := s₀) trivial).mpr (hn x)
    rw [← Nat.cast_le (α := ℕ∞),ENat.natCast_toNat hq]
  rw [he]
  exact orderMin_locus (h := h) a _ _

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
