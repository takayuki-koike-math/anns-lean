module

public import ANNS.ChapterIII.CupCycles

/-! # ANNS III.2, (202)–(203). The product on integral simplicial cohomology -/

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


abbrev proj (X : SSet.{u}) (F : Type v) [Ring F] (n : ℕ) : Z X F n →ₗ[ℤ] Cohomology X F n :=
  (B X F n).mkQ

def act (e : p+q=n) (f : Z X F p) :
    Cohomology X F q →ₗ[ℤ] Cohomology X F n :=
  (B X F q).liftQ ((proj X F n).comp (multiplyZ e f)) (fun g h =>
    (Submodule.Quotient.mk_eq_zero _).mpr (right_boundary e f g h))

theorem act_proj (e : p+q=n) (f : Z X F p) (g : Z X F q) :
    act e f (proj X F q g) = proj X F n (multiplyZ e f g) := rfl

def pair (e : p+q=n) : Z X F p →ₗ[ℤ] Cohomology X F q →ₗ[ℤ] Cohomology X F n where
  toFun := act e
  map_add' a b := by
    apply LinearMap.ext
    intro z
    obtain ⟨g,rfl⟩ := (B X F q).mkQ_surjective z
    change proj X F n (multiplyZ e (a+b) g) =
      proj X F n (multiplyZ e a g) + proj X F n (multiplyZ e b g)
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' k a := by
    apply LinearMap.ext
    intro z
    obtain ⟨g,rfl⟩ := (B X F q).mkQ_surjective z
    change proj X F n (multiplyZ e (k • a) g) = k • proj X F n (multiplyZ e a g)
    rw [map_smul,LinearMap.smul_apply,map_smul]

def cup (e : p+q=n) : Cohomology X F p →ₗ[ℤ] Cohomology X F q →ₗ[ℤ] Cohomology X F n :=
  (B X F p).liftQ (pair e) (by
    intro f h
    apply LinearMap.ext
    intro z
    obtain ⟨g,rfl⟩ := (B X F q).mkQ_surjective z
    exact (Submodule.Quotient.mk_eq_zero _).mpr (left_boundary e f g h))

theorem cup_proj (e : p+q=n) (f : Z X F p) (g : Z X F q) :
    cup e (proj X F p f) (proj X F q g) = proj X F n (multiplyZ e f g) := rfl

end ANNS.ChapterIII.IntersectionCup
