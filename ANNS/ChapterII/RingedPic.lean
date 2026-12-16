module

public import ANNS.ChapterII.RingedEffective

/-! # II.3.104. Picard classes and effective descent

The domain is the quotient of actual invertible module sheaves by isomorphism.
The group structure is transported from Čech cohomology, and addition and
negation are computed by multiplying and inverting transition functions.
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

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Atlas
variable (A : Atlas X)

theorem recover : A.framed.atlas.cech = A.cech := by
  refine congrArg (leg (units X).obj 1 A.total) (cl_eq_mk A.framed.a A.a _ _ ?_)
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext l; fin_cases l <;> rfl⟩
  let Z := meet A.U ![i,j]
  have hi : Z ≤ A.U i := fun _ hx ↦ hx 0
  have hj : Z ≤ A.U j := fun _ hx ↦ hx 1
  have h : edge (units X).obj A.U A.a i j hi hj = A.a ![i,j] :=
    res_id _ _
  apply (unitSection X Z).injective
  apply Additive.toMul.injective
  apply Units.ext
  exact (A.coeff_g i j hi hj).trans (congrArg (fun z ↦ (unitSection X Z z).toMul.val) h)

end Atlas

abbrev Line (X : RingedSpace.{u}) := {M : Modules.Mod X // Modules.Invertible M}

def lineRelation (X : RingedSpace.{u}) : Setoid (Line X) where
  r M N := Nonempty (M.val ≅ N.val)
  iseqv := {
    refl M := ⟨Iso.refl M.val⟩
    symm := fun h ↦ h.map Iso.symm
    trans := fun ⟨i⟩ ⟨j⟩ ↦ ⟨i ≪≫ j⟩ }

def Pic (X : RingedSpace.{u}) := Quotient (lineRelation X)

def lineClass (M : Modules.Mod X) (h : Modules.Invertible M) : Pic X :=
  Quotient.mk (lineRelation X) ⟨M,h⟩

def framing (M : Line X) : Framing M.val := (Framing.frames_iff.mpr M.property).some

def toCech (X : RingedSpace.{u}) : Pic X ≃ Global (units X) 1 := by
  refine Equiv.ofBijective (Quotient.lift (fun M ↦ (framing M).atlas.cech)
    (s := lineRelation X) (fun M N ↦ ((framing M).remark_3_104_iso_iff (framing N)).mp)) ⟨?_,?_⟩
  · intro M N
    refine Quotient.inductionOn₂ M N ?_
    exact fun A B h ↦ Quotient.sound (((framing A).remark_3_104_iso_iff (framing B)).mpr h)
  · intro z
    obtain ⟨A,rfl⟩ := Atlas.onto z
    exact ⟨lineClass A.moduleSheaf A.invertible,
      ((framing ⟨A.moduleSheaf,A.invertible⟩).independent A.framed).trans A.recover⟩

instance (X : RingedSpace.{u}) : AddCommGroup (Pic X) := (toCech X).addCommGroup

def remark_3_104 (X : RingedSpace.{u}) : Pic X ≃+ Global (units X) 1 :=
  (toCech X).addEquiv

theorem remark_3_104_apply (h : Modules.Invertible M) (c : Framing M) :
    remark_3_104 X (lineClass M h) = c.atlas.cech := (framing ⟨M,h⟩).independent c

def ofData (c : Atlas X) := lineClass c.moduleSheaf c.invertible

theorem ofData_cech (c : Atlas X) : remark_3_104 X (ofData c) = c.cech :=
  (remark_3_104_apply c.invertible c.framed).trans c.recover

theorem ofData_add (c e : Atlas X) : ofData (c.tensor e) = ofData c + ofData e := by
  apply (remark_3_104 X).injective
  rw [map_add,ofData_cech,ofData_cech,ofData_cech,Atlas.tensor_cech]

theorem ofData_neg (c : Atlas X) : ofData c.dual = -ofData c := by
  apply (remark_3_104 X).injective
  rw [map_neg,ofData_cech,ofData_cech,Atlas.dual_cech]

end Descent
end ANNS.ChapterII.Ringed
