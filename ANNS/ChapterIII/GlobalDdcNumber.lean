module

public import ANNS.ChapterIII.ManifoldCurrentNumber
public import ANNS.ChapterIII.RemovablePshAlgebra

/-! # ANNS III.2.102. ddᶜ for a single global weight and its Lelong number, in atlas and coefficient notation -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open Plurisubharmonic Plurisubharmonic.LelongNumber
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

namespace Potential

open PotentialCurrent (factor factor_pos)

theorem Valid.scale (hu : Valid A U u) {c : ℝ} (hc : 0 < c) :
    Valid A U (Plurisubharmonic.scale c ∘ u) := by
  refine ⟨hu.psh.scale_pos hc,hu.dense.trans (closure_mono ?_)⟩
  intro y hy
  exact mt (PotentialCurrent.scale_bottom _ _).mp hy

def ofFunction (hu : Valid A ⊤ u) : Data A where
  domain _ := ⊤
  center _ := trivial
  function _ := u
  valid _ := hu
  compat _ _ x _ _ := SameAt.refl _ x _

def ddc (hu : Valid A ⊤ u) : Global A :=
  (ofFunction (hu.scale factor_pos)).toGlobal

theorem ddc_chart (hu : Valid A ⊤ u) (ha : A.Admits a) :
    localCurrent a ⊤ (Plurisubharmonic.scale factor ∘ u) =
      AnalyticGeometry.Integration.Lelong.ddc
        (Bidegree.regular MeasureTheory.volume (region a ⊤)
          (Hypersurface.lift (realValue (u ∘ a.e.symm)))) :=
  (PotentialCurrent.ddc_potential (hu.local ha)).symm

theorem number_ddc (h : A.Pure n) (hn : 0 < n) (hu : Valid A ⊤ u) (x : X) :
    currentNumber (ddc hu) x = A.lelong u x := by
  let _ : NeZero (A.chart x).dim := ⟨fun e ↦ hn.ne' ((h x).symm.trans e)⟩
  have hv := (hu.local (A.admits_chart x)).valid (mem_coords (A.mem x) trivial)
  change 2 * Real.pi * number (Plurisubharmonic.scale factor ∘ (u ∘ (A.chart x).e.symm))
      ((A.chart x).e x) = number (u ∘ (A.chart x).e.symm) ((A.chart x).e x)
  rw [scaled hv factor_pos,PotentialCurrent.factor,mul_inv_cancel_left₀ (by positivity)]

end Potential

end Atlas
end ANNS.ChapterIII.ComplexGeometry
