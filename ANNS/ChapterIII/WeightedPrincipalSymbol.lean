module

public import ANNS.ChapterIII.WirtingerSymbol

/-! # ANNS III.2.107. The principal matrix with its volume density, bundle metric and cutoff -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

namespace Window

variable (W : Window a) {l : ℕ}

def amplitude (t : Side) (d : RealSlot a.val.dim) (j : Slot a.val.dim r k l)
    (i : Slot a.val.dim r p q) (z : H a.val.dim) : ℂ :=
  (factor g a.val.e z : ℂ) * W.small.val (a.val.e.symm z) *
    entry g h a z (wedgeDir t d (unit i)) (unit j)

theorem amplitude_fn (t : Side) (d : RealSlot a.val.dim) (j : Slot a.val.dim r k l)
    (i : Slot a.val.dim r p q) :
    ChartFunction a (tsupport W.small.val) (W.amplitude g h t d j i) where
  smooth :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((factor_smooth g a.val.admitted).mono inter_subset_left)).mul (W.small.smooth a)).mul
      (entry_smooth g h a _ _)
  vanish z _ hz := by
    rw [amplitude,image_eq_zero_of_notMem_tsupport hz,Complex.ofReal_zero,mul_zero,zero_mul]

def coeff (t : Side) (d : RealSlot a.val.dim) (j : Slot a.val.dim r k l)
    (i : Slot a.val.dim r p q) : Factor (H a.val.dim) :=
  ((W.amplitude_fn g h t d j i).toFactor W.small.compact W.small.within_base).bar

theorem coeff_in (t : Side) (d : RealSlot a.val.dim) (j : Slot a.val.dim r k l)
    (i : Slot a.val.dim r p q) {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    (W.coeff g h t d j i).val z = conj (W.amplitude g h t d j i z) :=
  congrArg conj (clip_in _ hz)

def contract (C : Slot a.val.dim r p q → Factor (H a.val.dim)) (u : Tests P p q)
    (z : H a.val.dim) : ℂ :=
  ∑ i, (C i).val z * coordRead W.big i u z

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

theorem contract_ae (C : Slot a.val.dim r p q → Factor (H a.val.dim)) (u : Tests P p q) :
    ⇑(∑ i,(C i).act ((W.frame g h p q).dual i (embed g h p q u))) =ᵐ[MeasureTheory.volume]
      clip a (W.contract C u) := by
  let S := fun i ↦ (W.frame g h p q).dual i (embed g h p q u)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ (C i).act (S i)),
    ae_all_iff.mpr (fun i ↦ (C i).act_ae (S i)),
    ae_all_iff.mpr (fun i ↦ W.frame_dual g h i u)] with z he hm hd
  rw [he,Finset.sum_apply]
  by_cases hz : z ∈ a.val.domain
  · rw [clip_in _ hz,contract]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hm i]; unfold S; rw [hd i,clip_in _ hz]
  rw [clip_out _ hz]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hm i]; unfold S; rw [hd i,clip_out _ hz,mul_zero]

end Window

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
