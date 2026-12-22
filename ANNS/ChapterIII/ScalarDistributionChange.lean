module

public import ANNS.ChapterIII.ScalarDistributionDegree

/-! # ANNS III.2.139–140. Coordinate invariance of the two real differentials on scalar currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a b : P.Display)

theorem empty_eq (hn : ¬ (U : Set (H n)).Nonempty) (S T : LocalCurrent U) : S = T := by
  apply action_ext
  intro φ v
  have he : φ = 0 := TestFunction.ext fun z => φ.zero_on_compl fun hz => hn ⟨z,hz⟩
  rw [he,TensorProduct.zero_tmul,map_zero,map_zero]

theorem same_dim {V : Opens (H n)} {f g : H n → H n} (h : Biholomorphic f g U V)
    (S : LocalCurrent V) : transport h S = pullCurrent h S := by
  apply action_ext
  intro φ v
  rw [transport_action,pullCurrent_action]

theorem transport_side (h : Biholomorphic F G U W) (s : Side) (S : LocalCurrent W) :
    transport h (onCurrents W s S) = onCurrents U s (transport h S) := by
  by_cases he : (U : Set (H n)).Nonempty
  · obtain rfl := h.dimension he
    rw [same_dim,same_dim,formula_125_currents]
  exact empty_eq he _ _

theorem pull_side (h : a.base ≤ b.base) (s : Side) (S : LocalCurrent b.domain) :
    a.pullDistribution b h (onCurrents b.domain s S) =
      onCurrents a.domain s (a.pullDistribution b h S) := by
  rw [Display.pullDistribution,LinearMap.comp_apply,LinearMap.comp_apply,restriction_commutes,
    transport_side]

theorem pull_d (h : a.base ≤ b.base) (S : LocalCurrent b.domain) :
    a.pullDistribution b h (d (currentDirection b.domain) S) =
      d (currentDirection a.domain) (a.pullDistribution b h S) :=
  intertwine_d (a.pullDistribution b h) (R:=currentDirection b.domain)
    (S:=currentDirection a.domain) (pull_side a b h) S

theorem pull_dc (h : a.base ≤ b.base) (S : LocalCurrent b.domain) :
    a.pullDistribution b h (dc (currentDirection b.domain) S) =
      dc (currentDirection a.domain) (a.pullDistribution b h S) :=
  intertwine_dc (a.pullDistribution b h) (R:=currentDirection b.domain)
    (S:=currentDirection a.domain) (pull_side a b h) S

end ANNS.ChapterIII.ComplexGeometry.CurrentDR