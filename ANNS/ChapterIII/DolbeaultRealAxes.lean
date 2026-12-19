module

public import ANNS.ChapterIII.HodgeRealSymbol
public import ANNS.ChapterIII.PairedRealCoordinates

/-! # ANNS III.2.120. Interleaved real directions in an arbitrary complex frame -/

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

namespace LaplaceChart
open Wirtinger Paired
variable {Ω : Opens (H m)} {z : H m} {i j : Fin (m*2)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def label (m : ℕ) : RealSlot m ≃ Fin (m*2) :=
  Equiv.ofBijective (Sum.elim (fun i ↦ Paired.index i 0) (fun i ↦ Paired.index i 1))
    (by
      apply (Fintype.bijective_iff_surjective_and_card _).mpr
      constructor
      · intro j
        obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
        fin_cases k
        · exact ⟨Sum.inl i,rfl⟩
        · exact ⟨Sum.inr i,rfl⟩
      · simp [RealSlot,mul_two])

def axisR (i : Fin (m*2)) := Paired.join m (Pi.single i 1)

theorem axisR_label (i : RealSlot m) : axisR (label m i) = axis i := by
  cases i
  · exact join_real _
  · exact join_imag _

def wedgeR (t : Side) (i : Fin (m*2)) : Module.End ℂ (Coeff m r) :=
  wedgeDir t ((label m).symm i)

theorem real_principal (t : Side) (f : H m → ℂ) (z : H m) (v : Coeff m r) :
    principal t f z v = ∑ i : Fin (m*2), fderiv ℝ f z (axisR i) • wedgeR t i v := by
  refine Fintype.sum_equiv (label m) _ _ fun i ↦ ?_
  rw [axisR_label,wedgeR,Equiv.symm_apply_apply]

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
