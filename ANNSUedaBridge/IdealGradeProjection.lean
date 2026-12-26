module

public import ANNSUedaBridge.IdealGradePiece
public import ANNSUedaBridge.FormalIVStageUnit
public import ANNSUedaBridge.FormalModuleInverseImage

/-! # ANNS IV.2.5. Projection -/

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
namespace IdealGrade

variable {R : LocRingSpC}

theorem outside (D : DefiningIdeal R) (E : Sh D.object) (x : R.space)
    (hx : x ∉ D.support) (z : At (push D E) x) : z = 0 := by
  obtain ⟨A,_,a,s,rfl⟩ := atGerm_exists (push D E) (B := ⊤) trivial z
  let L : Opens R.space := ⟨D.supportᶜ,D.closed.isOpen_compl⟩
  let i : A ⊓ L ≤ A := inf_le_left
  have b : x ∈ A ⊓ L := ⟨a,hx⟩
  have e : Coherence.cut (push D E) i s = 0 := by
    apply sec_ext (R := D.object) (M:=E) (B:=D.pre (A ⊓ L))
    intro p h
    exact (h.2 p.property).elim
  rw [← atGerm_cut (M:=push D E) i b, e, map_zero]

def step (J : DefiningIdeal R) (n : ℕ) :
    (powerIdeal J (n+1)).asModule ⟶ (powerIdeal J n).asModule where
  val := {
    app U := ModuleCat.ofHom (X := (powerIdeal J (n+1)).asModule.val.obj U)
      (Y := (powerIdeal J n).asModule.val.obj U)
      ((((powerIdeal J (n+1)).sub.ι).val.app U).hom.codRestrict ((powerIdeal J n).sub.obj U)
        (fun s x b => Ideal.pow_le_pow_right (Nat.le_succ n) (s.property x b)))
    naturality := by intro U V g; ext s; rfl }

abbrev projection (J : DefiningIdeal R) (n : ℕ) :=
  pullUnit (thick J 0) (powerIdeal J n).asModule
instance projection_epi (J : DefiningIdeal R) (n : ℕ) : Epi (projection J n) := by
  apply (TensorStalk.epi_iff (X:=R.space.toRingedSpace) _).mpr
  intro x
  by_cases h : x ∈ (thick J 0).support
  · exact pullUnit_onto (thick J 0) _ ⟨x,h⟩
  intro z
  exact ⟨0,(outside (thick J 0) (piece J n) x h _).trans
    (outside (thick J 0) (piece J n) x h z).symm⟩

theorem projection_zero (J : DefiningIdeal R) (n : ℕ) (x : R.space)
    (z : At (powerIdeal J n).asModule x) :
    atMap (projection J n) x z = 0 ↔ value (powerIdeal J n) x z ∈ J.atPoint x ^ (n+1) := by
  rw [← kernel_criterion]
  by_cases h : x ∈ (thick J 0).support
  · exact pullUnit_zero (thick J 0) _ ⟨x,h⟩ z
  rw [(thick J 0).off_support h,← Ideal.one_eq_top,one_smul]
  exact iff_of_true (outside (thick J 0) (piece J n) x h _) Submodule.mem_top

theorem step_value (J : DefiningIdeal R) (n : ℕ) (x : R.space)
    (z : At (powerIdeal J (n+1)).asModule x) :
    value (powerIdeal J n) x (atMap (step J n) x z) = value (powerIdeal J (n+1)) x z := by
  obtain ⟨A,_,a,s,rfl⟩ := atGerm_exists _ (B := ⊤) trivial z
  rw [atGerm_map]
  apply congrArg (forgetStalk R x).symm
  change (powerIdeal J n).inclusion x (Coherence.germ (powerIdeal J n).asModule a ((step J n).val.app (op A) s)) =
    (powerIdeal J (n+1)).inclusion x (Coherence.germ _ a s)
  rw [DefiningIdeal.inclusion_germ, DefiningIdeal.inclusion_germ]
  rfl

end IdealGrade
end ANNS.ChapterIV.SteinLimit
