module

public import ANNS.ChapterIII.CupCechWindows
public import ANNS.ChapterIII.RealPullConstants

/-! # ANNS III.2, (202)–(203). Integrating a locally constant multiple on a simplex -/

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

namespace Diagram
variable (D : Diagram A Y)

theorem local_add (x : Y _⦋p⦌) (a : P.Display) (ha : Fits (D.param x) a.base)
    (e : a.base ≤ U) (u v : P.RealForms U q) (η : ScalarForm A) :
    D.periods p (localProduct (u+v) η) x =
      D.periods p (localProduct u η) x + D.periods p (localProduct v η) x := by
  rw [D.local_product_eq x a ha e,D.local_product_eq x a ha e,D.local_product_eq x a ha e]
  change localIntegral _ ((u.val ⟨a,e⟩ + v.val ⟨a,e⟩) * (inFrames P η).val ⟨a,le_top⟩) = _
  rw [add_mul,localIntegral_add ((D.smooth x).display a ha)]

theorem local_constant (x : Y _⦋p⦌) (a : P.Display) (ha : Fits (D.param x) a.base)
    (e : a.base ≤ U) (v : RealSections U) (η : ScalarForm A)
    (z : ℤ) (h : ∀ y,∀ hy : y ∈ simplex p,v.val ⟨D.param x y,e (ha hy)⟩ = (z : ℝ)) :
    D.periods p (localProduct (P.constantZero U v) η) x =
      (z : ℂ) * D.periods p η x := by
  rw [D.local_product_eq x a ha e,D.periods_eq x ⟨sameChart a,le_top⟩ ha]
  apply localIntegral_mul
  intro y hy
  have hu := ha hy
  have hk := P.constant_at v a hu (e hu)
  rw [real_read _ _ e hu,h y hy,Complex.ofReal_intCast,unitForm_apply] at hk
  rw [Function.comp_apply,wedge_eval,hk,smul_mul_assoc,one_mul]
  rfl

end Diagram

end ANNS.ChapterIII.IntersectionCup
