module

public import ANNSUedaBridge.FormalAdicReduced

/-! # ANNS IV.2.18. The intrinsic thickenings have the ambient reduced ideal as their defining equations -/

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

open Tower
namespace FormalSpace
open JetStage

abbrev inner (J : DefiningIdeal R) (n : ℕ) := thick (Intrinsic.ideal (object J)) n

def innerMap (J : DefiningIdeal R) (n : ℕ) : (inner J n).object ⟶ R :=
  (inner J n).inclusionMap ≫ inclusionMap J

theorem inner_ideal (J : DefiningIdeal R) (n : ℕ) (p : J.base) :
    (inner J n).atPoint p = (vanishingIdeal J p) ^ (n+1) :=
  power_at (Intrinsic.ideal (object J)) (n+1) p

theorem inner_stalk (J : DefiningIdeal R) (n : ℕ) (q : (inner J n).base)
    (x : LocalRing R q.val.val) :
    (innerMap J n).val.stalkMap q x = (inner J n).germRestrict q (Model.entry J q.val x) := by
  refine (ConcreteCategory.congr_hom (LocRingSpC.comp_stalk
    (inner J n).inclusionMap (inclusionMap J) q) x).trans ?_
  exact congrArg ((inner J n).germRestrict q) (inclusion_stalk J q.val x)

theorem inner_germ (J : DefiningIdeal R) {p : J.base} (hp : p.val ∈ B)
    (a : Ringed.Sections R.space B) :
    germAt (object J) (x:=p) (U:=J.pre B) hp (Model.restrictAnalytic J J.support B a) =
    Model.entry J p (germAt R hp a) :=
  (Model.entry_germ J p hp a).symm

variable (h : IsComplexSpace R) (hj : J.IsCoherent)
include h hj

theorem inner_presentation (n : ℕ) : ClosedEmbedding.Presentation (innerMap J n) := by
  apply ClosedCriterion.presentation
  · exact J.closed.isClosedEmbedding_subtypeVal.comp (inner J n).inclusion_closed
  intro q a
  obtain ⟨b,rfl⟩ := (inner J n).germRestrict_surjective q a
  obtain ⟨x,t⟩ := approx_intrinsic h hj q.val n b
  refine ⟨x,?_⟩
  refine (inner_stalk J n q x).trans (sub_eq_zero.mp ?_)
  refine (map_sub ((inner J n).germRestrict q) (Model.entry J q.val x) b).symm.trans ?_
  exact ((inner J n).germRestrict_ker q).ge ((inner_ideal J n q.val).ge t)

theorem inner_kernel (n : ℕ) (B : Opens R.space) (a : Ringed.Sections R.space B) :
    (innerMap J n).val.c.app (op B) a = 0 ↔ a ∈ (thick (reducedIdeal J) n).onOpen B := by
  change (inner J n).restriction (J.pre B) (Model.restrictAnalytic J J.support B a) = 0 ↔ _
  rw [DefiningIdeal.kernel_iff,DefiningIdeal.onOpen_iff,DefiningIdeal.onOpen_iff]
  constructor
  · intro v y
    by_cases hy : y.val ∈ J.support
    · let p : J.base := ⟨y.val,hy⟩
      have t := v (⟨p,y.property⟩ : J.pre B)
      change germAt (object J) (x:=p) (U:=J.pre B) y.property _ ∈ (inner J n).atPoint p at t
      rw [inner_ideal,inner_germ J,entry_power h hj] at t
      rw [thick,power_at]
      exact t
    · have t : y.val ∉ (thick (reducedIdeal J) n).support := by
        rwa [thick_support,reduced_support hj]
      rw [DefiningIdeal.off_support _ t]
      exact Submodule.mem_top
  · intro v q
    have t := v (⟨q.val.val,q.property⟩ : B)
    rw [thick,power_at] at t
    change germAt (object J) (x:=q.val) (U:=J.pre B) q.property _ ∈ (inner J n).atPoint q.val
    rw [inner_ideal,inner_germ J,entry_power h hj]
    exact t

/-- Intrinsic n-jets of the completion are the n-jets cut out by the
reduced ideal in the original complex space. -/
def innerIso (n : ℕ) : Intrinsic.stage (object J) n ≅ (thick (reducedIdeal J) n).object :=
  (thick (reducedIdeal J) n).identify (inner_presentation h hj n) (inner_kernel h hj n)

theorem innerIso_over (n : ℕ) :
    (innerIso h hj n).hom ≫ (thick (reducedIdeal J) n).inclusionMap = innerMap J n :=
  (thick (reducedIdeal J) n).identify_comp (inner_presentation h hj n) (inner_kernel h hj n)

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
