module

public import ANNSUedaBridge.FormalModuleUnit

/-! # ANNS IV.2.19. The germ of the unit and the tensor comparison on a pure tensor -/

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

open PullbackStalk
open scoped TensorProduct

/-- Use the ambient definition of the stalk module also when the
presentation of the base as a subtype hides its ringed space. -/
scoped instance formalModuleAt (J : DefiningIdeal R) (p : J.base) (Q : Sh (object J)) :
    Module (LocalRing (object J) p) (At (R:=object J) Q p) :=
  Descent.Twist.LocalCoordinates.stalk_module (X := (object J).space.toRingedSpace) Q p

abbrev entryAt (J : DefiningIdeal R) (p : J.base) :
    LocalRing R p.val →+* LocalRing (object J) p := Model.entry J p

/-- The tensor generator of the pullback, before specializing to the
morphism from a formal completion. -/
def tensorGenerator {X Y : RingedSpace.{0}} (f : X ⟶ Y) (x : X) (M : Modules.Mod Y) :
    Descent.Twist.LocalCoordinates.stalk M (atBase f x) →ₛₗ[sharp f x]
      Descent.Twist.LocalCoordinates.stalk ((Modules.inverse f).obj M) x where
  toFun z := linearEquiv f x M (PullbackStalk.pure f x M 1 z)
  map_add' u v := by
    let := algebra f x
    change linearEquiv f x M ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (atBase f x)] (u+v)) = _
    rw [TensorProduct.tmul_add,map_add]
    rfl
  map_smul' a z := by
    let := algebra f x
    change linearEquiv f x M ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (atBase f x)] (a • z)) =
      sharp f x a • linearEquiv f x M
        ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (atBase f x)] z)
    have d : a • (1 : X.presheaf.stalk x) = sharp f x a := mul_one _
    rw [← map_smul,← TensorProduct.smul_tmul,d,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

/-- The unit of the pullback on stalks. -/
def pulled (J : DefiningIdeal R) (M : Sh R) (p : J.base) :
    At M p.val →ₛₗ[entryAt J p] At (R:=object J) ((pull J).obj M) p where
  toFun := tensorGenerator (ambient J) p M
  map_add' := map_add (tensorGenerator (ambient J) p M)
  map_smul' a z := (map_smulₛₗ (tensorGenerator (ambient J) p M) a z).trans
    (congrArg (fun t : LocalRing (object J) p => t • tensorGenerator (ambient J) p M z)
      (DFunLike.congr_fun (ambient_stalk J p) a))

/-- On stalks the natural map sends an analytic germ to its expansion. -/
def expanded (J : DefiningIdeal R) (M : Sh R) (p : J.base) :
    At M p.val →ₛₗ[entryAt J p] At (R:=object J) (sheaf J M) p :=
  (atMap (R:=object J) (tensorHom J M) p).comp (pulled J M p)

theorem expanded_germ (J : DefiningIdeal R) (p : J.base) (b : p.val ∈ B) (s : Coherence.Sec M B) :
    expanded J M p (atGerm M b s) =
      atGerm (R:=object J) (sheaf J M) (B:=J.pre B) (x:=p) b (expand J M B s) := by
  have e := congrArg (fun f : M ⟶ (push J).obj (sheaf J M) => f.val.app (op B) s)
    (tensorHom_eq J M)
  refine Eq.trans (congrArg (atMap (R:=object J) (tensorHom J M) p)
    (one_germ (ambient J) p M (U:=B) b s)) ?_
  exact (atGerm_map (R:=object J) (tensorHom J M) (B:=J.pre B) (x:=p) b
    (pullSection (ambient J) M B s)).trans
    (congrArg (atGerm (R:=object J) (sheaf J M) (B:=J.pre B) (x:=p) b) e)


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
