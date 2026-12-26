module

public import ANNSUedaBridge.JetFiniteIntrinsic
public import ANNSUedaBridge.CechFinal
public import ANNS.ChapterII.CompactFrechetScalar
public import ANNS.ChapterIII.CoherentSectionTopology

/-! # ANNS IV.2.27, IV.2.30. Stabilization of the actual jet kernels in finite dimension -/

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


theorem restriction_down (J : DefiningIdeal R) (M : Sh R) (q : ℕ) (d : m ≤ n) :
    rho J M q n ≫ (jets J M q).map (homOfLE d).op = rho J M q m := by
  change (groups J.base q).map ((invImage J).map ((additive R).map (Powers.proj J M n))) ≫
    (groups J.base q).map ((invImage J).map ((additive R).map (Powers.down J M d))) = _
  rw [← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,Powers.proj_down]
  rfl

theorem decreasing (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :
    Antitone (jetKernel J M q) := by
  intro i j d x v
  rw [mem_jetKernel] at v ⊢
  rw [← restriction_down J M q d,ConcreteCategory.comp_apply,v,map_zero]

def kernelOrder (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :
    ℕ →o (Submodule ℂ (onCenter J M q))ᵒᵈ where
  toFun i := OrderDual.toDual (jetKernel J M q i)
  monotone' := fun _ _ d => decreasing J M q d

variable (A : ANM) [CompactSpace A.center.space] {F : Sh A.X} (hF : Coherent F) (q : ℕ)
include hF

/-- The stabilization part of Proposition IV.2.30(i). -/
theorem stable_kernel (hf : FiniteDimensional ℂ (onCenter A.I F q)) :
    ∃ k, ∀ n ≥ k, Kfor A.I F q = jetKernel A.I F q n := by
  obtain ⟨k,e⟩ := IsArtinian.monotone_stabilizes (kernelOrder A.I F q)
  have t : ∀ n ≥ k, jetKernel A.I F q k = jetKernel A.I F q n :=
    fun n l => congrArg OrderDual.ofDual (e n l)
  refine ⟨k,fun n d => le_antisymm (Kfor_le A hF q n) ?_⟩
  rw [equation_284 A hF q,← t n d]
  apply le_iInf
  intro i
  rw [t (max k i) (le_max_left _ _)]
  exact decreasing A.I F q (le_max_right _ _)

theorem zero_intersection (hi : Injective (rhoHatLinear A.I F q)) :
    (⨅ n, jetKernel A.I F q n) = ⊥ := by
  rw [← equation_284 A hF q]
  exact LinearMap.ker_eq_bot.mpr hi

end JetCohomology
end ANNS.ChapterIV.SteinLimit
