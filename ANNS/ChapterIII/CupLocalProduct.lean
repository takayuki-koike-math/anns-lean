module

public import ANNS.ChapterIII.CupChartPeriods
public import ANNS.ChapterIII.ChernLocalData

/-! # ANNS III.2, (202)–(203). Wedge with a closed global form on a trivializing open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000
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
variable {M : Type} [TopologicalSpace M] {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

variable {Y : SSet.{0}}

/-- A local form in line-bundle displays wedged with a global scalar form. -/
def localProduct (u : P.RealForms U q) (η : ScalarForm A) : P.BaseForm U where
  val a := u.val a * (inFrames P η).val ⟨a.val,le_top⟩
  change a b ha hb e := by
    rw [map_mul,← u.property.1 a b ha hb e,← (inFrames P η).change a b le_top le_top e]

theorem base_eq {u v : P.BaseForm U} (h : ∀ a,u.val a = v.val a) : u = v := by
  cases u
  cases v
  cases funext h
  rfl

theorem localProduct_d (u : P.RealForms U q) {η : ScalarForm A} (hd : ClosedTest η) :
    (localProduct u η).exterior = localProduct (P.realD U q u) η := by
  apply base_eq
  intro a
  have hd' : d (direction a.val.domain) ((inFrames P η).val ⟨a.val,le_top⟩) = 0 :=
    inFrames_closed (P:=P) hd a.val
  exact wedge_closed_right (u.property.2 a).1 hd'

namespace Diagram
variable (D : Diagram A Y)

theorem local_product_eq (x : Y _⦋p⦌) (a : P.Display) (ha : Fits (D.param x) a.base)
    (e : a.base ≤ U) (u : P.RealForms U q) (η : ScalarForm A) :
    D.periods p (localProduct u η) x =
      localIntegral (a.e ∘ D.param x) (u.val ⟨a,e⟩ * (inFrames P η).val ⟨a,le_top⟩) :=
  D.periods_eq x ⟨a,e⟩ ha _

theorem local_stokes (x : Y _⦋p+1⦌) (a : P.Display) (ha : Fits (D.param x) a.base)
    (e : a.base ≤ U) (u : P.RealForms U q) {η : ScalarForm A} (hd : ClosedTest η) :
    differential Y ℂ p (D.periods p (localProduct u η)) x =
      D.periods (p+1) (localProduct (P.realD U q u) η) x := by
  rw [← D.stokes x ⟨a,e⟩ ha,localProduct_d _ hd]

theorem local_res (x : Y _⦋p⦌) (a : P.Display) (ha : Fits (D.param x) a.base)
    (e : a.base ≤ W) (j : W ≤ U) (u : P.RealForms U q) (η : ScalarForm A) :
    D.periods p (localProduct (P.realRes q j u) η) x =
      D.periods p (localProduct u η) x := by
  rw [D.local_product_eq x a ha e,D.local_product_eq x a ha (e.trans j)]
  rfl

theorem local_sub (x : Y _⦋p⦌) (a : P.Display) (ha : Fits (D.param x) a.base)
    (e : a.base ≤ U) (u v : P.RealForms U q) (η : ScalarForm A) :
    D.periods p (localProduct (u-v) η) x =
      D.periods p (localProduct u η) x - D.periods p (localProduct v η) x := by
  rw [D.local_product_eq x a ha e,D.local_product_eq x a ha e,D.local_product_eq x a ha e]
  change localIntegral _ ((u.val ⟨a,e⟩ - v.val ⟨a,e⟩) * (inFrames P η).val ⟨a,le_top⟩) = _
  rw [sub_mul,localIntegral_sub ((D.smooth x).display a ha)]


theorem local_global (x : Y _⦋p⦌) (a : P.Display) (ha : Fits (D.param x) a.base)
    (u : P.RealForms ⊤ q) (η : ScalarForm A) :
    D.periods p (localProduct u η) x =
      D.periods p (wedge (common u) η) x := by
  rw [D.local_product_eq x a ha le_top,D.periods_eq x ⟨sameChart a,le_top⟩ ha]
  exact congrArg (fun z : Local a.domain =>
    localIntegral (a.e ∘ D.param x) (z * (inFrames P η).val ⟨a,le_top⟩)) (common_read a u).symm

end Diagram

end ANNS.ChapterIII.IntersectionCup
