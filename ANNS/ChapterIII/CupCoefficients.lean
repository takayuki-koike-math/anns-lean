module

public import ANNS.ChapterIII.CupProperties
public import ANNS.ChapterI.IntegralCoefficientMaps

/-! # ANNS III.2, (202)–(203). Compatibility with the change of coefficients from integers to real and complex numbers -/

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


universe w
variable {G : Type w} [Ring G]

def additive (l : F →+* G) : F →ₗ[ℤ] G where
  toFun := l
  map_add' := map_add l
  map_smul' i x := map_zsmul l i x

def coeffZ (l : F →+* G) (z : Z X F n) : Z X G n :=
  ⟨coefficientMap X (additive l) n z.val,by
    change differential X G n _ = 0
    rw [← coefficientMap_d,show differential X F n z.val = 0 from z.property,map_zero]⟩

theorem coeff_aw (l : F →+* G) (e : p+q=n) (f : Cochain X F p) (g : Cochain X F q) :
    coefficientMap X (additive l) n (aw e f g) =
      aw e (coefficientMap X (additive l) p f) (coefficientMap X (additive l) q g) :=
  funext fun _ => map_mul l _ _

theorem coeff_cup (l : F →+* G) (e : p+q=n) (f : Cohomology X F p) (g : Cohomology X F q) :
    coefficientCohomology X (additive l) n (cup e f g) =
      cup e (coefficientCohomology X (additive l) p f)
        (coefficientCohomology X (additive l) q g) := by
  obtain ⟨f,rfl⟩ := (B X F p).mkQ_surjective f
  obtain ⟨g,rfl⟩ := (B X F q).mkQ_surjective g
  exact congrArg (proj X G n) (show coeffZ l (multiplyZ e f g) =
    multiplyZ e (coeffZ l f) (coeffZ l g) from Subtype.ext (coeff_aw l e f.val g.val))

def unity (X : SSet.{u}) (F : Type v) [Ring F] : Z X F 0 :=
  ⟨fun _ => 1,by
    change differential X F 0 _ = 0
    funext s
    rw [differential_apply,Fin.sum_univ_two]
    simp⟩

theorem cup_one (f : Cohomology X F n) :
    cup (p:=n) (q:=0) rfl f (proj X F 0 (unity X F)) = f := by
  obtain ⟨f,rfl⟩ := (B X F n).mkQ_surjective f
  have e : multiplyZ rfl f (unity X F) = f := by
    apply Subtype.ext
    funext s
    change f.val (window 0 _ s) * 1 = f.val s
    rw [window_full,mul_one]
  exact congrArg (proj X F n) e

end ANNS.ChapterIII.IntersectionCup
