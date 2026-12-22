module

public import ANNS.ChapterIII.CurveOrders

/-! # ANNS Exercise III.2 and (220). The quotient at a point for arbitrary signed divisors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open DefiningIdeal KodairaEmbedding Principal
attribute [local instance] ANNS.ChapterII.sections_additive

theorem higher_zero {M : Mod R} (hq : SkyscraperSize R M) (q : ℕ) :
    IsZero ((Underlying.D (X:=R.space.toTopCat) (structureSheaf R) (q+1)).obj M) := by
  let _ := hq.2.2
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => (Underlying.compare M (q+1)).injective ?_⟩
  exact (Underlying.flasque_zero _ q _).trans (Underlying.flasque_zero _ q _).symm

abbrev twistOf (h : IsComplexManifold R) (D : Weil.Divisor R) : Mod R :=
  Cartier.Twist.sheaf (Cartier.ofWeil h D)

section
variable (h : IsComplexManifold R) (b : PureDim R 1)
variable (D : Weil.Divisor R) (p : R.space)

def plusPoint := D + single (point h b p)

theorem kernel_iso :
    Nonempty (twistOf h D ≅ Fiber.kernelSheaf p (twistOf h (plusPoint h b D p))) := by
  let m := Cartier.Twist.rank (Cartier.ofWeil h (plusPoint h b D p))
  apply (class_eq_iff (Cartier.Twist.rank _) (Fiber.kernel_invertible p h b m)).mp
  rw [Fiber.kernel_class p h b m]
  change lineOf h D = lineOf h (plusPoint h b D p) - _
  rw [plusPoint,map_add,add_sub_cancel_right]

theorem point_sequence [T1Space R.space] :
    let M := twistOf h (plusPoint h b D p)
    Nonempty (twistOf h D ≅ Fiber.kernelSheaf p M) ∧
      (quotientSequence (Fiber.cut p M)).ShortExact ∧
      AtPoint (Fiber.sheaf p M) p ∧ SkyscraperSize R (Fiber.sheaf p M) ∧
      ∀ q : ℕ, IsZero ((Underlying.D (X:=R.space.toTopCat)
        (structureSheaf R) (q+1)).obj (Fiber.sheaf p M)) := by
  let m := Cartier.Twist.rank (Cartier.ofWeil h (plusPoint h b D p))
  have hc := Fiber.quotient_size p m
  exact ⟨kernel_iso h b D p,quotient_short _ (Fiber.mono p m),
    Fiber.concentrated p _,hc,higher_zero hc⟩


end

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

open Principal
variable [CompactSpace X]

theorem exercise_III_2_iii (D : Weil.Divisor A.object) (p : X) :
    let E := plusPoint A.manifold (A.pure_iff.mpr b) D p
    let M := twistOf A.manifold E
    Nonempty (twistOf A.manifold D ≅ Fiber.kernelSheaf (R:=A.object) p M) ∧
    AtPoint (Fiber.sheaf (R:=A.object) p M) p ∧
    SkyscraperSize A.object (Fiber.sheaf (R:=A.object) p M) ∧
    chi A.object M = chi A.object (twistOf A.manifold D) + 1 := by
  let _ : T1Space A.object.space := inferInstanceAs (T1Space X)
  obtain ⟨hi,_,hc,hs,_⟩ := point_sequence A.manifold (A.pure_iff.mpr b) D p
  refine ⟨hi,hc,hs,?_⟩
  change index A.object (lineOf A.manifold (D + single _)) =
    index A.object (lineOf A.manifold D) + 1
  rw [map_add,increments b]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex