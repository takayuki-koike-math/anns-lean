module

public import ANNSUedaBridge.JetRestrictionContinuous
public import ANNSUedaBridge.JetRestrictionInfinite

/-! # ANNS IV.2.27, IV.2.30. Finite-dimensional range with the subspace topology and a separation criterion -/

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
open Oka.Grauert.Serre
variable {κ : Type} {U : ι → Opens R.space}


open scoped QuotientGroup

/-- A continuous linear map with finite-dimensional Hausdorff range
induces a TVS isomorphism from its quotient even if E is not separated. -/
theorem range_equiv {E G : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [AddCommGroup G] [Module ℂ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℂ G]
    [T2Space G] [FiniteDimensional ℂ G] (P : Submodule ℂ E)
    (f : E →ₗ[ℂ] G) (h : P = LinearMap.ker f) (c : Continuous f) :
    ∃ e : (E ⧸ P) ≃L[ℂ] f.range,
      ∀ x : E, (e (Submodule.Quotient.mk x)).val = f x := by
  let e := (Submodule.quotEquivOfEq _ _ h).trans f.quotKerEquivRange
  have t (x : E) : (e (Submodule.Quotient.mk x)).val = f x := by
    change (f.quotKerEquivRange (Submodule.quotEquivOfEq _ _ h
      (Submodule.Quotient.mk x))).val = _
    rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivRange_apply_mk]
  have d : Continuous e := by
    apply P.isQuotientMap_mkQ.continuous_iff.mpr
    apply continuous_induced_rng.mpr
    exact c.congr (fun x => (t x).symm)
  exact ⟨⟨e,d,e.symm.toLinearMap.continuous_of_finiteDimensional⟩,t⟩

theorem separates {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {G : ℕ → Type} [∀ n,AddCommGroup (G n)] [∀ n,Module ℂ (G n)]
    [∀ n,TopologicalSpace (G n)] [∀ n,T2Space (G n)]
    (f : ∀ n,E →ₗ[ℂ] G n) (c : ∀ n, Continuous (f n))
    (k : (⨅ n, LinearMap.ker (f n)) = ⊥) : T2Space E := by
  apply T2Space.of_injective_continuous (f := fun x n => f n x) _ (continuous_pi c)
  intro x y e
  have v : x-y ∈ ⨅ n, LinearMap.ker (f n) := by
    rw [Submodule.mem_iInf]
    intro n
    exact LinearMap.mem_ker.mpr
      ((map_sub _ x y).trans (sub_eq_zero.mpr (congrFun e n)))
  rw [k,Submodule.mem_bot] at v
  exact sub_eq_zero.mp v

end JetCohomology
end ANNS.ChapterIV.SteinLimit
