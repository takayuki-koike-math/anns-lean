module

public import ANNSUedaBridge.FormalIVSeparatedLevels

/-! # ANNS IV.2.16. Closed submodules of finite modules over formal stalks -/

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
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem closed_stalk (h : IsFormal R) {A : Type} [AddCommGroup A] [Module (LocalRing R x) A]
    [Module.Finite (LocalRing R x) A] (L : Submodule (LocalRing R x) A)
    {z : A} (u : ∀ n, z ∈ L ⊔ part ((ideal R).atPoint x) A n) : z ∈ L := by
  have := (proposition_2_15 h).2 x
  suffices L.mkQ z ∈ (⊥ : Submodule (LocalRing R x) (A ⧸ L)) from
    (Submodule.Quotient.mk_eq_zero L).mp this
  rw [← Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _ (adic_radical R x),Submodule.mem_iInf]
  rintro (_|n)
  · rw [pow_zero,one_smul]
    exact Submodule.mem_top
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (u n)
  rw [map_add,show L.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hv,zero_add]
  have g : L.mkQ w ∈ (part ((ideal R).atPoint x) A n).map L.mkQ := ⟨w,hw,rfl⟩
  rw [Division.map_part] at g
  exact Submodule.smul_mono le_rfl le_top g

end FormalModules

end ANNS.ChapterIV.SteinLimit
