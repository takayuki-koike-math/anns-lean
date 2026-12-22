module

public import ANNS.ChapterIII.CupProperties

/-! # ANNS III.2, (202)–(203). Pullback along maps preserving all faces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Function
open scoped Simplicial BigOperators Classical
namespace ANNS.ChapterIII.IntersectionCup

open ANNS.Integral.SimplicialCochains

variable {n m p q r : ℕ}

universe u v
variable {X Y : SSet.{u}} {F : Type v} [Ring F]

open ANNS.Integral.NonnegativeCohomology (cycles boundary boundaries classOf)


/-- No smoothness hypothesis on degeneracies is needed in a triangulation. -/
structure FaceMap (X Y : SSet.{u}) where
  app : {p : ℕ} → X _⦋p⦌ → Y _⦋p⦌
  face : ∀ {p : ℕ} (s : X _⦋p+1⦌) (i : Fin (p+2)),
    app (X.δ i s) = Y.δ i (app s)

namespace FaceMap
variable (u : FaceMap X Y)

theorem segment (s : X _⦋n⦌) (e : r+m ≤ n) :
    u.app (window r e s) = window r e (u.app s) := by
  induction n generalizing r with
  | zero =>
    have : m = 0 := by omega
    subst m
    have : r = 0 := by omega
    subst r
    rw [window_full,window_full]
  | succ n ih =>
    cases r with
    | zero =>
      by_cases h : m = n+1
      · subst m
        rw [window_full,window_full]
      have w := ih (r:=0) (X.δ (Fin.last (n+1)) s) (by omega)
      rw [u.face,after_face _ _ (by simp;omega),after_face _ _ (by simp;omega)] at w
      exact w
    | succ r =>
      have w := ih (r:=r) (X.δ 0 s) (by omega)
      rw [u.face,before_face _ _ (by simp),before_face _ _ (by simp)] at w
      exact w

variable (F)

def read (p : ℕ) : Cochain Y F p →ₗ[ℤ] Cochain X F p where
  toFun a s := a (u.app s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_d (p : ℕ) (a : Cochain Y F p) :
    u.read F (p+1) (differential Y F p a) = differential X F p (u.read F p a) := by
  funext s
  change differential Y F p a (u.app s) = _
  rw [differential_apply,differential_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ)^i.val • ·) (congrArg a (u.face s i).symm)

def pull (p : ℕ) : Cohomology Y F p →ₗ[ℤ] Cohomology X F p :=
  ANNS.Integral.NonnegativeCohomology.cohomologyMap (differential Y F) (differential_square Y F)
    (differential X F) (differential_square X F) (u.read F) (u.read_d F) p

variable {F}

def cycle (a : Z Y F p) : Z X F p :=
  ⟨u.read F p a.val,by
    change differential X F p _ = 0
    rw [← u.read_d F p a.val,show differential Y F p a.val = 0 from a.property,map_zero]⟩

theorem pull_proj (a : Z Y F p) :
    u.pull F p (proj Y F p a) = proj X F p (u.cycle a) := rfl

theorem read_aw (e : p+q=n) (a : Cochain Y F p) (b : Cochain Y F q) :
    u.read F n (aw e a b) = aw e (u.read F p a) (u.read F q b) := by
  funext s
  change aw e a b (u.app s) =
    a (u.app (window 0 (by omega) s)) * b (u.app (window p (by omega) s))
  rw [u.segment,u.segment]
  rfl

theorem pull_cup (e : p+q=n) (a : Cohomology Y F p) (b : Cohomology Y F q) :
    u.pull F n (cup e a b) = cup e (u.pull F p a) (u.pull F q b) := by
  obtain ⟨a,rfl⟩ := (B Y F p).mkQ_surjective a
  obtain ⟨b,rfl⟩ := (B Y F q).mkQ_surjective b
  exact congrArg (proj X F n) (show u.cycle (multiplyZ e a b) =
    multiplyZ e (u.cycle a) (u.cycle b) from Subtype.ext (u.read_aw e a.val b.val))

end FaceMap


end ANNS.ChapterIII.IntersectionCup
