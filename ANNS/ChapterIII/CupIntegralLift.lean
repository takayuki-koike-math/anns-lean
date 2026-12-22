module

public import ANNS.ChapterIII.CupTransgression

/-! # ANNS III.2, (202)–(203). Integral lifts of the periods and invariance of the trace under coboundaries -/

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


/-- A single cochain with a specified integral cohomology class. -/
def Lifts (z : Z X ℤ n) (w : Cochain X F n) : Prop :=
  ∃ y : Z X F n,y.val = w ∧ proj X F n y =
    coefficientCohomology X (additive (Int.castRingHom F)) n (proj X ℤ n z)

theorem lift_cast (z : Z X ℤ n) :
    Lifts (F:=F) z (coefficientMap X (additive (Int.castRingHom F)) n z.val) :=
  ⟨coeffZ _ z,rfl,rfl⟩

theorem lift_unity (X : SSet.{u}) (F : Type v) [Ring F] :
    Lifts (F:=F) (unity X ℤ) (fun _ => 1) := by
  refine ⟨coeffZ (Int.castRingHom F) (unity X ℤ),funext fun s => ?_,rfl⟩
  exact map_one (Int.castRingHom F)

theorem Lifts.mul {z : Z X ℤ p} {t : Z X ℤ q} {w : Cochain X F p} {v : Cochain X F q}
    (hw : Lifts z w) (hv : Lifts t v) (e : p+q=n) :
    Lifts (multiplyZ e z t) (aw e w v) := by
  obtain ⟨y,rfl,hy⟩ := hw
  obtain ⟨x,rfl,hx⟩ := hv
  refine ⟨multiplyZ e y x,rfl,?_⟩
  rw [← cup_proj,← cup_proj,hy,hx,coeff_cup]

theorem Lifts.change {z : Z X ℤ (n+1)} {w v : Cochain X F (n+1)}
    (hw : Lifts z w) (f : Cochain X F n) (h : v - w = differential X F n f) :
    Lifts z v := by
  obtain ⟨y,rfl,hy⟩ := hw
  let b : Z X F (n+1) := boundary (differential X F) (differential_square X F) n f
  have k : proj X F (n+1) b = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (show b ∈ B X F (n+1) from ⟨f,rfl⟩)
  exact ⟨b+y,(sub_eq_iff_eq_add.mp h).symm,by rw [map_add,k,zero_add,hy]⟩

theorem Lifts.closed {z : Z X ℤ n} {w : Cochain X F n} (hw : Lifts z w) :
    differential X F n w = 0 := by
  obtain ⟨y,rfl,_⟩ := hw
  exact y.property

theorem Lifts.diff {z : Z X ℤ (n+1)} {w : Cochain X F (n+1)} (hw : Lifts z w) :
    ∃ f : Cochain X F n,w - coefficientMap X (additive (Int.castRingHom F)) _ z.val =
      differential X F n f := by
  obtain ⟨y,rfl,hy⟩ := hw
  have h : proj X F _ y = proj X F _ (coeffZ (Int.castRingHom F) z) := hy
  have hg := (Submodule.Quotient.eq (B X F (n+1))).mp h
  obtain ⟨f,hf⟩ := hg
  exact ⟨f,congrArg Subtype.val hf.symm⟩

end ANNS.ChapterIII.IntersectionCup
