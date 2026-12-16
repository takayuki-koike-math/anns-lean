module

public import ANNS.ChapterII.RingedDescent

/-! # II.3.104. Picard group in rank-one transition presentations

We quotient by changes of basis after common refinement. The group law is
transported from Čech cohomology and verified on transition data, including
dualization. Effective descent from these data to all invertible sheaves
is a separate question (compare Stacks 09NT and 09V1).
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

namespace Atlas

def dual (c : Atlas X) : Atlas X := ⟨c.I,c.U,c.total,-c.a,by rw [map_neg,c.closed,neg_zero]⟩

theorem dual_cech (c : Atlas X) : c.dual.cech = -c.cech := by
  have h : cl (-c.a) (by rw [map_neg,c.closed,neg_zero]) + cl c.a c.closed = 0 := by
    rw [← cl_add,cl_zero_iff]
    exact ⟨0,by rw [map_zero]; exact (neg_add_cancel c.a).symm⟩
  exact (congrArg (leg (units X).obj 1 c.total) (eq_neg_of_add_eq_zero_left h)).trans
    (map_neg _ _)

def relation (X : RingedSpace.{u}) : Setoid (Atlas X) where
  r := Gauge
  iseqv := {
    refl c := (gauge_iff c c).mpr rfl
    symm := fun {c e} h ↦ (gauge_iff e c).mpr ((gauge_iff c e).mp h).symm
    trans := fun {a b c} h k ↦ (gauge_iff a c).mpr (((gauge_iff a b).mp h).trans
      ((gauge_iff b c).mp k)) }

end Atlas

def PresentedPic (X : RingedSpace.{u}) := Quotient (Atlas.relation X)

def ofAtlas (c : Atlas X) : PresentedPic X := Quotient.mk _ c

def classify (X : RingedSpace.{u}) : PresentedPic X ≃ Global (units X) 1 := by
  refine Equiv.ofBijective (Quotient.lift Atlas.cech
    (s := Atlas.relation X) (fun c e ↦ (Atlas.gauge_iff c e).mp)) ⟨?_,?_⟩
  · intro c e
    refine Quotient.inductionOn₂ c e ?_
    exact fun a b h ↦ Quotient.sound ((Atlas.gauge_iff a b).mpr h)
  · intro x
    obtain ⟨c,h⟩ := Atlas.onto x
    exact ⟨ofAtlas c,h⟩

instance (X : RingedSpace.{u}) : AddCommGroup (PresentedPic X) := (classify X).addCommGroup

def remark_3_104_presented (X : RingedSpace.{u}) :
    PresentedPic X ≃+ Global (units X) 1 := (classify X).addEquiv

theorem ofAtlas_tensor (c e : Atlas X) : ofAtlas (c.tensor e) = ofAtlas c + ofAtlas e := by
  apply (remark_3_104_presented X).injective
  rw [map_add]
  exact Atlas.tensor_cech c e

theorem ofAtlas_dual (c : Atlas X) : ofAtlas c.dual = -ofAtlas c := by
  apply (remark_3_104_presented X).injective
  rw [map_neg]
  exact Atlas.dual_cech c

end Descent
end ANNS.ChapterII.Ringed
