module

public import ANNS.ChapterIII.NadelFits
public import ANNS.ChapterIII.KernelReconstruction

/-! # ANNS III.2.135. Linear coordinates of encoded holomorphic forms over the adapted opens -/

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


theorem vector_degree (c : Slot m 1 p q → ℂ) (j : Fin 1) : ofType p q (vector c j) := by
  rw [vector,Finset.sum_apply]
  apply Finset.sum_induction _ _ (fun _ _ => type_add) type_zero
  intro i _
  apply type_smul
  rw [DisplayProbe.unit,Pi.single_apply]
  split
  · exact basis_type _ _
  · exact type_zero

def readCoordinates (x : X) : W x →ₗ[ℂ] Slot d.dim 1 p 0 → ℂ :=
  LinearMap.pi fun i => (coord i).comp (E.read d x)

theorem coordinates_bijective (ha : E.adapted d) (hx : x ∈ d.base) :
    Bijective (readCoordinates E d x) := by
  constructor
  · intro v w he
    apply E.injective d ha x hx
    exact (expand (E.degree d x hx v)).symm.trans
      ((congrArg vector he).trans (expand (E.degree d x hx w)))
  intro f
  obtain ⟨v,hv⟩ := E.full d ha x hx (vector f) (vector_degree f)
  refine ⟨v,?_⟩
  funext i
  change coord i (E.read d x v) = _
  rw [hv,coord_vector]

def writeCoordinates (ha : E.adapted d) (x : X) : (Slot d.dim 1 p 0 → ℂ) →ₗ[ℂ] W x :=
  if hx : x ∈ d.base then
    (LinearEquiv.ofBijective (readCoordinates E d x) (coordinates_bijective E d ha hx)).symm.toLinearMap
  else 0

theorem write_read (ha : E.adapted d) (hx : x ∈ d.base) (v : W x) :
    writeCoordinates E d ha x (readCoordinates E d x v) = v := by
  rw [writeCoordinates,dite_eq_left hx]
  exact (LinearEquiv.ofBijective _ (coordinates_bijective E d ha hx)).symm_apply_apply _

theorem read_write (ha : E.adapted d) (hx : x ∈ d.base) (f : Slot d.dim 1 p 0 → ℂ) :
    readCoordinates E d x (writeCoordinates E d ha x f) = f := by
  rw [writeCoordinates,dite_eq_left hx]
  exact (LinearEquiv.ofBijective _ (coordinates_bijective E d ha hx)).apply_symm_apply _

theorem write_value (ha : E.adapted d) (hx : x ∈ d.base) (f : Slot d.dim 1 p 0 → ℂ) :
    E.read d x (writeCoordinates E d ha x f) = vector f := by
  exact (expand (E.degree d x hx _)).symm.trans (congrArg vector (read_write E d ha hx f))

def readBasis (ha : E.adapted d) : BasisChart Q.predicate d.base (Slot d.dim 1 p 0) where
  read := readCoordinates E d
  write := writeCoordinates E d ha
  left _ hx := write_read E d ha hx
  right _ hx := read_write E d ha hx
  good u x hx hu i := (E.good d ha x hx u).mp hu i.1
    ((exteriorBasis d.dim).coord (code i.2.1 i.2.2))
  constant v x hx := by
    apply (E.good d ha x hx _).mpr
    intro j l
    apply (good_const (l (vector v j))).congr
    filter_upwards [d.base.isOpen.eventually_mem hx] with y hy
    rw [write_value E d ha hy]


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
