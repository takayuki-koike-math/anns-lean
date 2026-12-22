module

public import ANNSUedaBridge.FormalModuleCompatible
public import ANNSUedaBridge.FormalModuleFunctor

/-! # ANNS IV.2.19. The tower of restricted finite stages and its canonical cone -/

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

open CategoryTheory.Limits
namespace Powers

def stages (J : DefiningIdeal R) (M : Sh R) : ℕᵒᵖ ⥤ Sh R where
  obj n := quotient J M n.unop
  map f := down J M (leOfHom f.unop)
  map_id n := down_refl J M n.unop
  map_comp _ _ := (down_trans J M _ _).symm

abbrev system (J : DefiningIdeal R) (M : Sh R) := stages J M ⋙ completion J

def cone (J : DefiningIdeal R) (M : Sh R) : Cone (system J M) where
  pt := sheaf J M
  π := {
    app := fun n => morphism J (proj J M n.unop)
    naturality := by
      intro n m f
      change 𝟙 _ ≫ morphism J (proj J M m.unop) =
        morphism J (proj J M n.unop) ≫ morphism J (down J M (leOfHom f.unop))
      rw [Category.id_comp,← morphism_comp,proj_down] }

variable (T : Cone (system J M)) {W : Opens J.base}

abbrev leg (n : ℕ) (W : Opens J.base) (t : Coherence.Sec T.pt W) :
    Vectors J (quotient J M n) W :=
  (T.π.app (op n)).val.app (op W) t

theorem leg_compatible (n : ℕ) (t : Coherence.Sec T.pt W) :
    onVectors J (down J M (Nat.le_succ n)) W (leg T (n+1) W t) = leg T n W t :=
  congrArg (fun k : T.pt ⟶ (system J M).obj (op n) => k.val.app (op W) t)
    (T.w (homOfLE (Nat.le_succ n)).op)

variable (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)

def liftValue (t : Coherence.Sec T.pt W) : Vectors J M W :=
  (compatible h hj hm (U:=W) (C:=J.support) (fun n => leg T n W t)
    (fun n => leg_compatible T n t)).choose

theorem lift_eq (n : ℕ) (t : Coherence.Sec T.pt W) :
    onVectors J (proj J M n) W (liftValue T h hj hm t) = leg T n W t :=
  (compatible h hj hm (U:=W) (C:=J.support) (fun n => leg T n W t)
    (fun n => leg_compatible T n t)).choose_spec.1 n
end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
