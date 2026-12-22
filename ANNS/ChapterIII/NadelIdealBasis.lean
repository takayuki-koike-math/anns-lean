module

public import ANNS.ChapterIII.NadelIdealTensor
public import ANNS.ChapterIII.NadelMonoLift
public import ANNS.ChapterIII.NadelLocalTensor
public import ANNS.ChapterIII.NadelHolCurrent
public import ANNS.ChapterII.RingedFreeKernel

/-! # ANNS III.2.135. Lifting exactly those coordinates lying in the ideal -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

open DisplayProbe
open LocalDolbeault Positivity TensorProduct




open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


open WeightedIntegral




open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame
variable {W : X → Type} [∀ y, AddCommGroup (W y)] [∀ y,Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H r) W)] {Q : Presentation A W r}
    (E : P.Encoding Q p) (d : P.Display)


open ANNS.ChapterII.Ringed.Descent
variable (J : DefiningIdeal A.object) (ha : E.adapted d)

theorem read_in_ideal (k : d.base ≤ U) (v : sec Q.sheaf U) (f : sec J.asModule U)
    (i : Slot d.dim 1 p 0) : readFunc E d ha k (J.sectionScalar f • v) i ∈ J.onOpen d.base := by
  let R := (readBasis E d ha).readMap (le_refl d.base)
  change R (resM k (J.sectionScalar f • v)) i ∈ J.onOpen d.base
  rw [res_smul]
  let t : A.Ring d.base := resR k (J.sectionScalar f)
  change R (t • resM k v) i ∈ J.onOpen d.base
  rw [map_smul,Pi.smul_apply]
  exact Ideal.mul_mem_right _ _ (J.res_mem (homOfLE k) (s := J.sectionScalar f) f.property)

theorem lift_in_basis (k : d.base ≤ U) (v : sec Q.sheaf U)
    (hv : ∀ i, readFunc E d ha k v i ∈ J.onOpen d.base) :
    ∃ t : sec (J.tensorWith Q.sheaf) d.base,
      (J.multiply Q.sheaf).val.app (Opposite.op (show Opens A.object.space from d.base)) t = resM k v := by
  let F := readBasis E d ha
  let f : Slot d.dim 1 p 0 → sec J.asModule d.base :=
    fun i => ⟨readFunc E d ha k v i,hv i⟩
  refine ⟨∑ i,pureTensor (f i) (F.basis le_rfl i),?_⟩
  rw [map_sum]
  simp only [J.multiply_pure]
  exact F.expansion le_rfl (resM k v)

theorem flat_coefficients (Q : Presentation A W r) : Modules.Flat Q.sheaf :=
  Twist.locally_free_flat Q.finite_locally_free.locallyFree


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
