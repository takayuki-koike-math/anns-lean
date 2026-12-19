module

public import ANNS.ChapterIII.DolbeaultChartScalar
public import ANNS.ChapterIII.RealCurrentCoordinates
public import ANNS.ChapterIII.LocalFormSmooth

/-! # ANNS III.2.120. Second order words in the sense of I.8.31 -/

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

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open LocalDolbeault
set_option backward.defeqAttrib.useBackward true

abbrev RSlot (m r p q : ℕ) := Fin (Fintype.card (Slot m r p q))

def relabel (m r p q : ℕ) : RSlot m r p q ≃ Slot m r p q :=
  (Fintype.equivFin _).symm

def basis (Ω : Opens (H m)) (l : RSlot m r p q) : Column Ω r :=
  fun j ↦ (1 : Scalar Ω) ⊗ₜ[ℂ] unit (relabel m r p q l) j

theorem value_basis (hz : z ∈ Ω) (l : RSlot m r p q) :
    value z (basis Ω l) = unit (relabel m r p q l) := by
  funext j
  change Bidegree.evaluate Ω z ((1 : Scalar Ω) ⊗ₜ[ℂ] unit (relabel m r p q l) j) =
    unit (relabel m r p q l) j
  rw [evaluate_basic,show (1 : Scalar Ω).val z = 1 from one_value hz,one_smul]

def entryR (l : RSlot m r p q) (u : Column Ω r) (y : Model m) : ℂ :=
  coord (relabel m r p q l) (value (Paired.join m y) u)

theorem entryR_smooth (l : RSlot m r p q) (u : Column Ω r) :
    ContDiffOn ℝ ∞ (entryR l u) (realDomain Ω) := by
  let i := relabel m r p q l
  exact (smooth_coordinate (u i.1) ((exteriorBasis m).coord (code i.2.1 i.2.2))).comp
    (Paired.join m).contDiff.contDiffOn (fun _ hy ↦ hy)

def effect (l : RSlot m r p q) (S T : First Ω r) (u : Column Ω r)
    (f : Model m → ℂ) (y : Model m) : ℂ :=
  entryR l (S.sq T u) y * f y +
    ∑ i, entryR l (S.low T i u) y * ANNS.EllipticLocal.diff [i] f y +
    ∑ j, ∑ i, entryR l (S.high T i j u) y * ANNS.EllipticLocal.diff [i,j] f y

def headValue (l : RSlot m r p q) (S T : First Ω r) (u : Column Ω r)
    (y ξ : Model m) : ℂ :=
  ∑ j, ∑ i, entryR l (S.high T i j u) y * (realCovector ξ i * realCovector ξ j)

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
