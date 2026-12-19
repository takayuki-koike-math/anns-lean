module

public import ANNS.ChapterIII.DolbeaultCurrentSheaf
public import ANNS.ChapterIII.SmoothFunctionAction

/-! # ANNS III.2.114. Multiplication of currents by global smooth functions is independent of coordinates -/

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


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction

namespace Display

variable (a b c : P.Display)

variable {f : X → ℂ}

def scalarOn (hf : P.SmoothOn ⊤ f) := hf.read ⟨a,le_top⟩

theorem scalarOn_at (hf : P.SmoothOn ⊤ f) (hx : x ∈ a.base) :
    (a.scalarOn hf).val (a.e x) = f x := by
  rw [scalarOn,hf.read_eq _ (a.to_domain hx),a.e.left_inv (a.source hx)]

theorem ev_scaled (hf : P.SmoothOn ⊤ f) (hx : x ∈ a.base)
    (η : Field (Test a.domain) a.dim) :
    Bidegree.Frame.ev (a.e x) (testField (a.scalarOn hf) η) =
      f x • Bidegree.Frame.ev (a.e x) η := by
  rw [ev_testField,scalarOn_at _ hf hx]

theorem send_scaled (hf : P.SmoothOn ⊤ f) (h : a.base ≤ b.base) (i j : Fin r)
    (η : Field (Test a.domain) a.dim) :
    a.send b h i j (testField (a.scalarOn hf) η) =
      testField (b.scalarOn hf) (a.send b h i j η) := by
  apply b.test_ext
  intro x hx
  rw [b.ev_scaled hf hx]
  by_cases hh : x ∈ a.base
  · rw [a.send_eq b _ _ _ _ hh,a.send_eq b _ _ _ _ hh,a.ev_scaled hf hh,map_smul,smul_comm]
  rw [a.send_out b _ _ _ _ hx hh,a.send_out b _ _ _ _ hx hh,smul_zero]

theorem transformCurrent_scaled (hf : P.SmoothOn ⊤ f) (h : a.base ≤ b.base)
    (S : DistributionColumn b.domain r) (i : Fin r) :
    currentField (a.scalarOn hf) (a.transformCurrent b h S i) =
      a.transformCurrent b h (fun j ↦ currentField (b.scalarOn hf) (S j)) i := by
  apply action_ext
  intro φ v
  rw [action_currentField,a.transformCurrent_action,a.transformCurrent_action]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [action_currentField,a.send_scaled]

theorem scaled_ext {S T : Field (Current a.domain) a.dim}
    (h : ∀ η,action a.domain S η = action a.domain T η) : S = T :=
  action_ext fun _ _ ↦ h _

end Display

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
