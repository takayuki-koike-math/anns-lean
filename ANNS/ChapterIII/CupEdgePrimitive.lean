module

public import ANNS.ChapterIII.CupChernProduct
public import ANNS.ChapterII.SingularEdgeSpaces

/-! # ANNS III.2, (202)–(203). Representatives for the comparison of II.3.81. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : TopCat.{0}} {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

variable {Y : SSet.{0}}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Matrix
attribute [local instance] OrderedCech.has_ext

open ExponentialSequence AnalyticGeometry

variable {K : Type} {f : K → Factor A}

open HodgeVolume

variable {T : Type} [Fintype T]

open ANNS.SmallSingular (singular)
variable {I : Type} {B : I → Opens M} {l : Y _⦋0⦌ → I}

open SingularEdge (Terms piece patches)
open ANNS.Integral
open ANNS.Integral.FirstQuadrant (single single_left single_same)
namespace Edge
variable {z : Comparison.A (GX M ℤ) B 2}
    {w : Z (singular M) ℤ 2}

def restricted (B : I → Opens M) (w : Z (singular M) ℤ 2) :=
  SingularEdge.restrict (ANNS.Integral.CechSimplicial.union (patches B)).ι 2 w

def Represents (hb : iSup B = ⊤) (hz : Comparison.d (GX M ℤ) B 2 z = 0)
    (w : Z (singular M) ℤ 2) : Prop :=
  SingularEdge.ordinaryClass M ℤ 2 w = SingularEdge.toSingular hb ℤ 2 (Comparison.cl z hz)

theorem primitive {hb : iSup B = ⊤} {hz : Comparison.d (GX M ℤ) B 2 z = 0}
    (e : Represents hb hz w) :
    ∃ a : SingularEdge.AT B ℤ, (SingularEdge.K B ℤ).d a =
      single (Terms (patches B) ℤ) 0 2 (ANNS.Integral.CechSimplicial.augmentation (patches B) ℤ 2 (restricted B w).val) -
        single (Terms (patches B) ℤ) 2 0 (SingularEdge.embed B ℤ 2 z) := by
  have h := congrArg (SingularEdge.toTotal hb ℤ 2) e
  rw [SingularEdge.toTotal_class,SingularEdge.toTotal_toSingular,SingularEdge.fromCover_cl] at h
  change Submodule.Quotient.mk (SingularEdge.unionCycle (patches B) ℤ 2 (restricted B w)) =
    Submodule.Quotient.mk (SingularEdge.cycle z hz) at h
  obtain ⟨a,ha⟩ := (Submodule.Quotient.eq _).mp h
  exact ⟨a.val,congrArg Subtype.val ha⟩


end Edge


end ANNS.ChapterIII.IntersectionCup
