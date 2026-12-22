module

public import ANNSUedaBridge.FormalModulePredicate

/-! # ANNS IV.2.19. Restriction and canonical expansion of analytic sections -/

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

def restrict (J : DefiningIdeal R) (M : Sh R) (i : V ⟶ U) :
    Vectors J M U →+ Vectors J M V where
  toFun f := ⟨fun p => f.val ⟨p.val,i.le p.property⟩,(predicate J M C).res i f.val f.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrict_smul (i : V ⟶ U) (a : Model.Sec J U) (s : Vectors J M U) :
    restrict J M i (a • s) = Model.restrict J i a • restrict J M i s := rfl

theorem sections_ext {s t : Vectors J M U} (e : ∀ p, s.val p = t.val p) : s = t :=
  Subtype.ext (funext e)

def fromOpen (J : DefiningIdeal R) (M : Sh R) (i : ∀ p : U, p.val.val ∈ B) :
    Coherence.Sec M B →+ Vectors J M U where
  toFun s := ⟨fun p => AdicCompletion.of (J.atPoint p.val.val) _ (atGerm M (i p) s),
    fun p _ => ⟨B,s,i p,Eventually.of_forall fun _ _ _ => rfl⟩⟩
  map_zero' := sections_ext fun p => map_zero ((AdicCompletion.of (J.atPoint p.val.val)
    (At M p.val.val)).toAddMonoidHom.comp (atGerm M (i p)))
  map_add' s t := sections_ext fun p => map_add ((AdicCompletion.of (J.atPoint p.val.val)
    (At M p.val.val)).toAddMonoidHom.comp (atGerm M (i p))) s t

abbrev expand (J : DefiningIdeal R) (M : Sh R) (B : Opens R.space) :
    Coherence.Sec M B →+ Vectors J M (J.pre B) :=
  fromOpen J M (fun p => p.property)

theorem fromOpen_smul (i : ∀ p : U,p.val.val ∈ B) (a : Sections R.space B)
    (s : Coherence.Sec M B) :
    fromOpen J M i (a • s) = Model.fromOpen J i a • fromOpen J M i s := by
  apply sections_ext
  intro p
  apply ModuleTower.ext
  intro n
  have r := act_rep (I := J.atPoint p.val.val) (M := At M p.val.val) (n := n)
    (c := (Model.fromOpen J i a).val p) (a := germAt R (i p) a)
    (z := (fromOpen J M i s).val p) (x := atGerm M (i p) s) rfl rfl
  exact (congrArg (reduce (J.atPoint p.val.val) (At M p.val.val) n)
    (atGerm_smul (i p) a s)).trans r.symm

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
