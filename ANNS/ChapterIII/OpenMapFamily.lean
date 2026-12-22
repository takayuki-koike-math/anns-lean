module

public import ANNS.ChapterIII.StrictSubspaceLocal

/-! # ANNS III.2.71–72. Compatible local maps out of an arbitrary open cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L B C : LocRingSpC} {α : Type}
open Modification IdentityGluing Cartier Cartier.Pullback
open QuotientCoherence (germAt germAt_res)
attribute [local instance] OpenLift.incl_open
variable {U : Opens R.space} {V : Opens T.space} {x : T.space}

theorem overlap_point (i : S ⟶ T) (j : L ⟶ T)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    {x : S.space} {y : L.space} (e : i.val.base x = j.val.base y) :
    ∃ (C : LocRingSpC) (a : C ⟶ S) (b : C ⟶ L) (p : C.space),
      LocallyRingedSpace.IsOpenImmersion a.val ∧ LocallyRingedSpace.IsOpenImmersion b.val ∧
      a ≫ i = b ≫ j ∧ a.val.base p = x ∧ b.val.base p = y := by
  let a := inclusion S (overlap i j)
  have h := enter_open i j
  obtain ⟨b,hb,eq⟩ := sub_open (enter i j) j (by
    rintro _ ⟨z,rfl⟩; exact z.property)
  let z : (S.restrict (overlap i j)).space := ⟨x,y,e.symm⟩
  exact ⟨_,a,b,z,OpenLift.incl_open _ _,hb,eq.symm,rfl,
    (embedding j).injective ((map_comp b j eq z).trans e)⟩

/-- The local sources need only map by open immersions. -/
structure Family (T R : LocRingSpC) (α : Type) where
  piece : α → LocRingSpC
  i : ∀ j, piece j ⟶ T
  immersion : ∀ j, LocallyRingedSpace.IsOpenImmersion (i j).val
  cover : ∀ x : T.space, ∃ j, x ∈ range (i j).val.base
  v : ∀ j, piece j ⟶ R
  agree : ∀ {C : LocRingSpC} (j k : α) (a : C ⟶ piece j) (b : C ⟶ piece k),
    LocallyRingedSpace.IsOpenImmersion a.val → LocallyRingedSpace.IsOpenImmersion b.val →
    a ≫ i j = b ≫ i k → a ≫ v j = b ≫ v k

attribute [local instance] Family.immersion
variable (D : Family T R α)

theorem Family.same (j k : α) (x : (D.piece j).space) (y : (D.piece k).space)
    (e : (D.i j).val.base x = (D.i k).val.base y) :
    (D.v j).val.base x = (D.v k).val.base y := by
  obtain ⟨C,a,b,p,ha,hb,eq,rfl,rfl⟩ := overlap_point _ _ e
  exact congrArg (fun f : C ⟶ R => f.val.base p) (D.agree j k a b ha hb eq)

def Family.fn (x : T.space) : R.space :=
  (D.v (D.cover x).choose).val.base ((D.cover x).choose_spec.choose)

theorem Family.fn_on (j : α) (p : (D.piece j).space) :
    D.fn ((D.i j).val.base p) = (D.v j).val.base p :=
  D.same _ _ _ _ (D.cover _).choose_spec.choose_spec

theorem Family.continuous : Continuous D.fn := by
  constructor
  intro W hw
  have e : D.fn ⁻¹' W = ⋃ j, (D.i j).val.base '' ((D.v j).val.base ⁻¹' W) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,p,rfl⟩ := D.cover x
      rw [mem_preimage,D.fn_on] at hx
      exact mem_iUnion.mpr ⟨j,p,hx,rfl⟩
    intro hx
    obtain ⟨j,p,hy,rfl⟩ := mem_iUnion.mp hx
    rw [mem_preimage,D.fn_on]
    exact hy
  rw [e]
  exact isOpen_iUnion fun j => (embedding (D.i j)).isOpenMap _
    (hw.preimage (D.v j).val.base.hom.continuous)

def Family.base : T.space.toTopCat ⟶ R.space.toTopCat := TopCat.ofHom ⟨D.fn,D.continuous⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent
