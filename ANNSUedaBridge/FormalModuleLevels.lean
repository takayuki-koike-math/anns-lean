module

public import ANNSUedaBridge.FormalModuleCorrections
public import ANNSUedaBridge.FormalModuleKilled

/-! # ANNS IV.2.19. The analytic quotient tower and its finite-order detection property -/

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

def includePower (J : DefiningIdeal R) (M : Sh R) (d : m ≤ n) : obj J M n ⟶ obj J M m where
  val := {
    app U := ModuleCat.ofHom (X := (obj J M n).val.obj U) (Y := (obj J M m).val.obj U)
      (((inc J M n).val.app U).hom.codRestrict ((Constraint.sub (condition J M m)).obj U)
        (fun s x b =>
          (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.succ_le_succ d)))
            (Constraint.mem (condition J M n) s b)))
    naturality := by intro U V g; ext s; rfl }

def down (J : DefiningIdeal R) (M : Sh R) (d : m ≤ n) : quotient J M n ⟶ quotient J M m :=
  cokernel.desc (inc J M n) (proj J M m) (by
    have e : inc J M n = includePower J M d ≫ inc J M m := by ext; rfl
    rw [e,Category.assoc,show inc J M m ≫ proj J M m = 0 from cokernel.condition _,comp_zero])

theorem proj_down (J : DefiningIdeal R) (M : Sh R) (d : m ≤ n) :
    proj J M n ≫ down J M d = proj J M m := cokernel.π_desc _ _ _

theorem down_refl (J : DefiningIdeal R) (M : Sh R) (n : ℕ) :
    down J M (le_refl n) = 𝟙 _ := by
  rw [← cancel_epi (proj J M n),proj_down,Category.comp_id]

theorem down_trans (J : DefiningIdeal R) (M : Sh R) {l : ℕ} (d : m ≤ n) (e : l ≤ m) :
    down J M d ≫ down J M e = down J M (e.trans d) := by
  rw [← cancel_epi (proj J M n), ← Category.assoc,proj_down,proj_down,proj_down]

variable (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
include h hj hm

theorem killed (x : R.space) (n : ℕ) :
    part (J.atPoint x) (At (quotient J M n) x) n = ⊥ :=
  part_eq_bot _ (at_surjective (proj J M n) x) fun z => (proj_zero h hj hm n z).mpr

theorem detects (x : R.space) (n : ℕ) (z w : AdicCompletion (J.atPoint x) (At M x)) :
    AdicCompletion.map (J.atPoint x) (atMap (proj J M n) x) z =
      AdicCompletion.map (J.atPoint x) (atMap (proj J M n) x) w ↔
    trunc (J.atPoint x) (At M x) n z = trunc (J.atPoint x) (At M x) n w :=
  quotient_map_eq _ (at_surjective (proj J M n) x) (proj_zero h hj hm n) z w

theorem detects_zero (x : R.space) (n : ℕ) (z : AdicCompletion (J.atPoint x) (At M x)) :
    AdicCompletion.map (J.atPoint x) (atMap (proj J M n) x) z = 0 ↔
    trunc (J.atPoint x) (At M x) n z = 0 :=
  quotient_map_zero _ (at_surjective (proj J M n) x) (proj_zero h hj hm n) z

end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
