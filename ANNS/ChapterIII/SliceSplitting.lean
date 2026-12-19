module

public import ANNS.ChapterIII.LinearTermOrder

/-! # ANNS III.2.99. Complementary complex lines and the projected columns of a transverse parametrization -/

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

variable (β : H n ≃L[ℂ] ℂ × H p)

def proj : H n →L[ℂ] H p := (ContinuousLinearMap.snd ℂ ℂ (H p)).comp β.toContinuousLinearMap

def dir : H n := β.symm (1,0)

def slice (y : Model p) (t : ℂ) : H n := β.symm (t,Atlas.Paired.join p y)

theorem split_proj : ∃ M : H p →L[ℂ] H n,(proj β).comp M = .id ℂ _ := by
  refine ⟨β.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ ℂ (H p)),?_⟩
  ext x i
  change (β (β.symm (0,x))).2 i = x i
  rw [β.apply_symm_apply]

theorem slice_base (y : Model p) (t : ℂ) : base (proj β) (slice β y t) = y := by
  change (Atlas.Paired.join p).symm (β (β.symm (t,Atlas.Paired.join p y))).2 = _
  rw [β.apply_symm_apply,(Atlas.Paired.join p).symm_apply_apply]

theorem slice_fst (y : Model p) (t : ℂ) : (β (slice β y t)).1 = t := by
  rw [slice,β.apply_symm_apply]

theorem slice_of_base {y : Model p} {z : H n} (hy : base (proj β) z = y) :
    slice β y (β z).1 = z := by
  subst y
  change β.symm ((β z).1, Atlas.Paired.join p ((Atlas.Paired.join p).symm (β z).2)) = z
  rw [(Atlas.Paired.join p).apply_symm_apply,Prod.mk.eta,β.symm_apply_apply]

theorem slice_add (y : Model p) (t r : ℂ) :
    slice β y (r+t) = r • dir β + slice β y t := by
  apply β.injective
  simp [slice,dir]

theorem complementary (G : H p →L[ℂ] H n)
    (hd : LinearMap.det ((proj β).comp G).toLinearMap ≠ 0)
    (f : H n →L[ℂ] ℂ) (hf : f ≠ 0) (hz : f.comp G = 0) :
    f (dir β) ≠ 0 := by
  intro he
  apply hf
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨u,hu⟩ := (LinearMap.equivOfDetNeZero ((proj β).comp G).toLinearMap hd).surjective
    ((β z).2)
  change (β (G u)).2 = (β z).2 at hu
  have hk : z - G u = (β (z - G u)).1 • dir β := by
    apply β.injective
    simp [dir,Prod.ext_iff,hu]
  have hh := congrArg f hk
  rw [map_sub,map_smul,he,smul_zero,
    show f (G u) = 0 from DFunLike.congr_fun hz u,sub_zero] at hh
  exact hh

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
