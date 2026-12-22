module

public import ANNSUedaBridge.FormalClosedIntrinsic

/-! # ANNS IV.2.17. Every intrinsic truncation of the closed subspace is a complex space -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

theorem inherited_thick_le (J : DefiningIdeal R) (n : ℕ) (p : J.base) :
    (thick (inherited J) n).atPoint p ≤
      (thick (Intrinsic.ideal J.object) n).atPoint p := by
  unfold thick
  rw [power_at,power_at]
  exact Ideal.pow_right_mono (inherited_le J p) _

theorem full_thick (J : DefiningIdeal R) (n : ℕ) :
    (thick (inherited J) n).support = Set.univ :=
  (thick_support _ _).trans (inherited_support J)

/-- First impose the equations inherited from the ambient stage and then
truncate intrinsically. This is the same as truncating Y directly. -/
def cutIso (J : DefiningIdeal R) (n : ℕ) :
    Intrinsic.stage (thick (inherited J) n).object n ≅ Intrinsic.stage J.object n :=
  IteratedQuotient.iso _ _ _ (matching (full_thick J n) n)
    (vanish_of_le (inherited_thick_le J n))

theorem cutIso_over (J : DefiningIdeal R) (n : ℕ) :
    (cutIso J n).hom ≫ (thick (Intrinsic.ideal J.object) n).inclusionMap =
      (thick (Intrinsic.ideal (thick (inherited J) n).object) n).inclusionMap ≫
        (thick (inherited J) n).inclusionMap :=
  IteratedQuotient.iso_comp _ _ _ _ _

/-- IV.2.17, finite-stage assertion. Only finite generation of the defining
equations is needed here. -/
theorem finite (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    (n : ℕ) : IsComplexSpace (Intrinsic.stage J.object n) := by
  let e := (cutIso J n).symm
  let _ := Modification.iso_open e
  exact Resolution.IdentityGluing.space_out e.hom
    ((Intrinsic.example_2_9 (analytic h hj n)).finite n)

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
