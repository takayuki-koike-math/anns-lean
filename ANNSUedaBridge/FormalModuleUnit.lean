module

public import ANNSUedaBridge.FormalModuleFunctor
public import ANNS.ChapterII.PullbackStalkGerm

/-! # ANNS IV.2.19. Canonical analytic expansion and the natural tensor-product homomorphism -/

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

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

abbrev push (J : DefiningIdeal R) := Modules.direct (ambient J)
abbrev pull (J : DefiningIdeal R) := Modules.inverse (ambient J)

theorem expand_cut (J : DefiningIdeal R) (i : A ≤ B) (s : Coherence.Sec M B) :
    expand J M A (Coherence.cut M i s) =
      restrict J M (homOfLE (show J.pre A ≤ J.pre B from fun _ u => i u)) (expand J M B s) :=
  sections_ext fun p => congrArg (AdicCompletion.of (J.atPoint p.val.val) (At M p.val.val))
    (atGerm_cut i p.property s)

/-- The map sending an analytic section to its compatible system of jets. -/
def unit (J : DefiningIdeal R) (M : Sh R) : M ⟶ (push J).obj (sheaf J M) where
  val := {
    app U := ModuleCat.ofHom (X := M.val.obj U) (Y := ((push J).obj (sheaf J M)).val.obj U)
      { toFun := expand J M U.unop
        map_add' := map_add (expand J M U.unop)
        map_smul' := fun a s => fromOpen_smul (J:=J) (M:=M)
          (U:=J.pre U.unop) (B:=U.unop) (fun p => p.property) a s }
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact expand_cut J i.unop.le }

theorem unit_natural (J : DefiningIdeal R) (f : M ⟶ N) :
    f ≫ unit J N = unit J M ≫ (push J).map (morphism J f) := by
  apply SheafOfModules.hom_ext
  ext U s
  exact (onVectors_fromOpen (J:=J) f (U:=J.pre U.unop) (B:=U.unop) (fun p => p.property) s).symm

/-- The source is the pullback of modules from II.3.99. The effect on
pure tensors is established by the pullback adjunction. -/
def tensorHom (J : DefiningIdeal R) (M : Sh R) : (pull J).obj M ⟶ sheaf J M :=
  (Modules.homEquiv (ambient J) M (sheaf J M)).symm (unit J M)

theorem tensorHom_eq (J : DefiningIdeal R) (M : Sh R) :
    (Modules.proposition_3_99_ii (ambient J)).unit.app M ≫
      (push J).map (tensorHom J M) = unit J M :=
  (Modules.homEquiv (ambient J) M (sheaf J M)).apply_symm_apply (unit J M)

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
