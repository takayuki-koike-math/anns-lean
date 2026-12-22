module

public import ANNS.ChapterIII.OpenIsolated
public import ANNS.ChapterIII.ToroidalTrivialization

/-! # ANNS III.2, pp. 515 and 517–518. Multiplicative Cousin by descent of local equations with isolated zeros. -/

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

namespace OpenCurve

open Function OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison Descent
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

open Picard ANNS.ChapterIII.FiberExpansion.CechOne
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {ι : Type}
  {V : ι → Opens X} {P : ι → X → ℂ} {x : X}

open Kazama.Toroidal.Multipliers

/-- Only one patch meets any prescribed zero. The diagonal transition is always 1. -/
structure Equations (M : Atlas X) (V : ι → Opens X) (P : ι → X → ℂ) : Prop where
  good : ∀ i x,x ∈ V i → M.Good (P i) x
  nz : ∀ i j x,x ∈ V i → x ∈ V j → i ≠ j → P i x ≠ 0

namespace Equations

variable (h : Equations M V P)

def factor (P : ι → X → ℂ) (i j : ι) (x : X) : ℂ := if i = j then 1 else P i x / P j x

include h in
theorem transition (i j : ι) : On M (V i ⊓ V j) (factor P i j) := by
  unfold factor
  by_cases he : i = j
  · subst j
    simp only [↓reduceIte]
    exact ⟨fun _ _ => analyticAt_const,fun _ _ => one_ne_zero⟩
  simp only [he,↓reduceIte]
  refine ⟨fun x hx => ?_,fun x hx => div_ne_zero (h.nz i j x hx.1 hx.2 he)
    (h.nz j i x hx.2 hx.1 (Ne.symm he))⟩
  exact AnalyticAt.div (h.good i x hx.1) (h.good j x hx.2)
    (by change P j ((M.chart x).e.symm ((M.chart x).e x)) ≠ 0
        rw [(M.chart x).e.left_inv (M.mem x)]
        exact h.nz j i _ hx.2 hx.1 (Ne.symm he))

include h in
theorem at_zero {i j : ι} (hi : x ∈ V i) (hj : x ∈ V j) :
    P j x * factor P i j x = P i x := by
  by_cases he : i = j
  · subst j; simp [factor]
  rw [factor,ite_eq_right he,mul_div_cancel₀ _ (h.nz j i x hj hi (Ne.symm he))]

def cycle (h : Equations M V P) : Cycle M V where
  t := factor P
  unit := h.transition
  triple i j k x hi hj hk := by
    by_cases he : j = k
    · subst k; simp [factor]
    apply mul_left_cancel₀ (h.nz k j x hk hj (Ne.symm he))
    rw [← mul_assoc,h.at_zero hj hk,h.at_zero hi hj,h.at_zero hi hk]

include h in
theorem glue (hV : iSup V = ⊤) (h0 : Subsingleton (M.units.H 1)) :
    ∃ f : X → ℂ,(∀ x,M.Good f x) ∧ ∀ i,∃ g : X → ℂ,On M (V i) g ∧
      ∀ x ∈ V i,f x = P i x * g x := by
  obtain ⟨s,hs,he⟩ := h.cycle.trivialize hV h0
  have ha (x : X) : ∃ i,x ∈ V i :=
    Opens.mem_iSup.mp (show x ∈ iSup V by rw [hV]; exact trivial)
  choose a ha using ha
  let f := fun x => P (a x) x * s (a x) x
  have hf (i : ι) (x : X) (hi : x ∈ V i) : f x = P i x * s i x := by
    unfold f
    rw [he (a x) i x (ha x) hi,← mul_assoc]
    exact congrArg (· * s (a x) x) (h.at_zero (ha x) hi).symm
  refine ⟨f,fun x => ?_,fun i => ⟨s i,hs i,hf i⟩⟩
  apply (show M.Good (P (a x) * s (a x)) x from
    AnalyticAt.mul (h.good _ _ (ha x)) ((hs _).hol _ (ha x))).congr
  filter_upwards [(V (a x)).isOpen.mem_nhds (ha x)] with y hy
  exact (hf (a x) y hy).symm

end Equations

end OpenCurve

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
