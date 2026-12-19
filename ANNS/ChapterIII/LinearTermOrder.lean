module

public import ANNS.ChapterIII.ChartStalkFormula
public import ANNS.ChapterIII.TransverseDisc

/-! # ANNS III.2.99. Order one is equivalent to transversality along a given complex line -/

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

variable {f : H n → ℂ} {z : H n}
open scoped Weierstrass

theorem line_deriv (hf : AnalyticAt ℂ f z) (v : H n) :
    HasDerivAt (fun t : ℂ ↦ f (t • v + z)) (fderiv ℂ f z v) 0 := by
  have hi : HasDerivAt (fun t : ℂ ↦ t • v + z) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℂ)).smul_const v).add_const z)
  have hh := hf.differentiableAt.hasFDerivAt
  have hh' : HasFDerivAt f (fderiv ℂ f z) ((0 : ℂ) • v + z) := by simpa using hh
  exact hh'.comp_hasDerivAt (0:ℂ) hi

theorem radial_one (hf : AnalyticAt ℂ f z) (v : H n) :
    radial (Oka.germAt f z hf) v = 1 ↔ f z = 0 ∧ fderiv ℂ f z v ≠ 0 := by
  let g := fun t : ℂ ↦ f (t • v + z)
  have hg : AnalyticAt ℂ g 0 :=
    hf.comp_of_eq (analyticAt_id.smul analyticAt_const |>.add analyticAt_const) (by simp)
  rw [Oka.germAt,radial_fun]
  change analyticOrderAt g 0 = 1 ↔ _
  have h0 : g 0 = f z := by simp [g]
  have hd : deriv g 0 = fderiv ℂ f z v := (line_deriv hf v).deriv
  rw [← h0,← hd]
  refine ⟨fun h ↦ ?_,fun ⟨hz,hn⟩ ↦ hg.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hn⟩
  have hz := (analyticOrderAt_ne_zero.mp (show analyticOrderAt g 0 ≠ 0 by rw [h];simp)).2
  refine ⟨hz,fun he ↦ ?_⟩
  have hm : (↑(2:ℕ) : ℕ∞) ≤ analyticOrderAt g 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg]
    intro i hi
    interval_cases i <;> simp [he,hz]
  rw [h] at hm
  norm_num at hm

theorem derivative_one (hf : AnalyticAt ℂ f z) (hu : pointOrder (Oka.germAt f z hf) = 1) :
    f z = 0 ∧ fderiv ℂ f z ≠ 0 := by
  have h' : pointOrder (Oka.germAt f z hf) = ↑(1:ℕ) := hu.trans Nat.cast_one.symm
  obtain ⟨v,hv,_⟩ := common_line h' h'
  obtain ⟨hz,hm⟩ := (radial_one hf v).mp (hv.trans Nat.cast_one)
  exact ⟨hz,fun he ↦ hm (by rw [he];rfl)⟩

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
