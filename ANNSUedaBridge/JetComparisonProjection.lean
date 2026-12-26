module

public import ANNSUedaBridge.JetComparisonComponents

/-! # ANNS IV.2.28. Recovering every compatible family, with uniqueness -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule



variable (A : ANM) [CompactSpace A.center.space] {F : Sh A.X} (hF : Coherent F) (q : ℕ)

theorem coefficient_π (n : ℕ) (x : onFormal A.I F q) :
    limit.π (jets A.I F q) (op n) ((jetComparison A hF q).hom x) =
      formalCoefficient A hF q n x := by
  rw [← ConcreteCategory.comp_apply,jetComparison_proj,formalCoefficient_apply]
  rfl

theorem coherent_tuple (x : onFormal A.I F q) :
    (fun i => formalCoefficient A hF q i x) ∈ compatible A.I F q := by
  intro i j d
  change truncation A.I F q d (formalCoefficient A hF q j x) = formalCoefficient A hF q i x
  rw [← coefficient_π,← coefficient_π]
  exact ConcreteCategory.congr_hom (limit.w (jets A.I F q) (homOfLE d).op)
    ((jetComparison A hF q).hom x)

def linearComparisonMap :
    onFormal A.I F q →ₗ[ℂ] compatible A.I F q :=
  (LinearMap.pi (formalCoefficient A hF q)).codRestrict _ (coherent_tuple A hF q)

theorem coefficients_injective : Function.Injective (linearComparisonMap A hF q) := by
  intro x y e
  apply coefficients_ext A hF q
  intro n
  rw [← formalCoefficient_apply,← formalCoefficient_apply]
  exact congrFun (congrArg Subtype.val e) n

omit [CompactSpace A.center.space] in
theorem compatible_realized (x : compatible A.I F q) :
    ∃ z : ↥(limit (jets A.I F q)), Towers.evaluate z = x.val := by
  apply Towers.realize
  funext i
  exact sub_eq_zero.mpr (x.property i (i+1) (Nat.le_succ i)).symm

theorem coefficients_surjective : Function.Surjective (linearComparisonMap A hF q) := by
  intro x
  obtain ⟨z,hz⟩ := compatible_realized A q x
  obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso (jetComparison A hF q).hom).2 z
  refine ⟨y,Subtype.ext ?_⟩
  funext i
  exact (coefficient_π A hF q i y).symm.trans (congrFun hz i)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
