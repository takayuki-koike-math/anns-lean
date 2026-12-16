module

public import ANNS.ChapterII.SingularEdgeCover
public import ANNS.ChapterII.GoodDegreeOverlap

/-! # ANNS II.3.81, II.3.85. Recover both signs for an arbitrary cover, even on disconnected overlaps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

theorem path_primitive (hu : iSup U = ⊤) (a : A (GX X G) U 1)
    (ha : d (GX X G) U 1 a = 0) (c : SingularCycles X G)
    (e : SingularEdge.toSingular hu G 1 (cl a ha) = singularClass c) :
    ∃ b : ANNS.Integral.CechSimplicial.Cochain (complexes U) G 0 0,
      ANNS.Integral.CechSimplicial.coboundary (complexes U) G 0 0 b = SingularEdge.embed U G 1 a ∧
      ANNS.Integral.CechSimplicial.differential (complexes U) G 0 0 b =
        - ANNS.Integral.CechSimplicial.augmentation (complexes U) G 1 (restrictSmall U c).val := by
  have ht := congrArg (SingularEdge.toTotal hu G 1) e
  change SingularEdge.toTotal hu G 1 (SingularEdge.toSingular hu G 1 (cl a ha)) =
    SingularEdge.toTotal hu G 1 (SingularEdge.ordinaryClass X G 1 c) at ht
  rw [SingularEdge.toTotal_toSingular,SingularEdge.fromCover_cl,SingularEdge.toTotal_class] at ht
  let M := fun p q ↦ ANNS.Integral.CechSimplicial.Cochain (complexes U) G q p
  let K := ANNS.Integral.CechSimplicial.signedDiagram (complexes U) G
  obtain ⟨b,hb⟩ := (Submodule.Quotient.eq (p := (K.total.boundary K.d_square 1).range)).mp ht
  have he := congrArg Subtype.val hb
  have h₁ := congrFun (congrFun he 1) 0
  have h₂ := congrFun (congrFun he 0) 1
  let A := SingularEdge.embed U G 1 a
  let C := ANNS.Integral.CechSimplicial.augmentation (complexes U) G 1 (restrictSmall U c).val
  change ANNS.Integral.CechSimplicial.coboundary (complexes U) G 0 0 (b.val 0 0) + 0 =
    ANNS.Integral.FirstQuadrant.single M 1 0 A 1 0 - ANNS.Integral.FirstQuadrant.single M 0 1 C 1 0 at h₁
  change 0 + (-1 : ℤ)^0 • ANNS.Integral.CechSimplicial.differential (complexes U) G 0 0 (b.val 0 0) =
    ANNS.Integral.FirstQuadrant.single M 1 0 A 0 1 - ANNS.Integral.FirstQuadrant.single M 0 1 C 0 1 at h₂
  rw [add_zero,ANNS.Integral.FirstQuadrant.single_same,ANNS.Integral.FirstQuadrant.single_left _ (by decide),sub_zero] at h₁
  rw [zero_add ((-1 : ℤ)^0 • ANNS.Integral.CechSimplicial.differential (complexes U) G 0 0 (b.val 0 0)),pow_zero,one_smul,ANNS.Integral.FirstQuadrant.single_same,
    ANNS.Integral.FirstQuadrant.single_left _ (by decide),zero_sub] at h₂
  exact ⟨b.val 0 0,h₁,h₂⟩

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
