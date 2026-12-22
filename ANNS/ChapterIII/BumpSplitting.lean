module

public import ANNS.ChapterIII.BumpObstruction

/-! # ANNS III.2.181. Exactness at the difference of restrictions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping

open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open CategoryTheory.Abelian
open Set
attribute [local instance] has_ext
variable {X : TopCat.{0}} {F G : AbSheaf X} {U V W T : Opens X} {n : ℕ}

theorem obstruction_eq_zero (x : S F.obj (U ⊓ V)) :
    obstruction F U V x = 0 ↔ ∃ (a : S F.obj U) (b : S F.obj V),
      res F.obj (inf_le_left : U ⊓ V ≤ U) a - res F.obj (inf_le_right : U ⊓ V ≤ V) b = x := by
  let Q := Opens.mayerVietorisSquare U V
  let e := AddCommGrpCat.biprodIsoProd (Sheaf.H'.{0} F 0 U) (Sheaf.H'.{0} F 0 V)
  let D := Q.δ F 0 1 rfl
  let d := Q.fromBiprod F 0
  have ex : (ShortComplex.mk d D (Q.fromBiprod_δ F 0 1 rfl)).Exact :=
    (Q.sequence_exact F 0 1 rfl).exact 1
  have r (a : ambient F U 0) (b : ambient F V 0) :
      zeroth F (U ⊓ V) (d (e.inv (a,b))) =
        res F.obj inf_le_left (zeroth F U a) - res F.obj inf_le_right (zeroth F V b) := by
    have w : d (e.inv (a,b)) = Along.restriction (inf_le_left : U ⊓ V ≤ U) a -
        Along.restriction (inf_le_right : U ⊓ V ≤ V) b :=
      Q.fromBiprod_biprodIsoProd_inv_apply F (n := 0) a b
    rw [w,map_sub,zeroth_res,zeroth_res]
  change D ((zeroth F (U ⊓ V)).symm x) = 0 ↔ _
  constructor
  · intro h
    obtain ⟨z,k⟩ := (ShortComplex.ab_exact_iff _).mp ex ((zeroth F (U ⊓ V)).symm x) h
    obtain ⟨⟨a,b⟩,rfl⟩ := (ConcreteCategory.bijective_of_isIso e.inv).2 z
    change d (e.inv (a,b)) = (zeroth F (U ⊓ V)).symm x at k
    exact ⟨_,_,(r a b).symm.trans ((congrArg (zeroth F _) k).trans
      ((zeroth F _).apply_symm_apply _))⟩
  rintro ⟨a,b,rfl⟩
  obtain ⟨a,rfl⟩ := (zeroth F U).surjective a
  obtain ⟨b,rfl⟩ := (zeroth F V).surjective b
  rw [← r a b,AddEquiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (Q.fromBiprod_δ F 0 1 rfl) (e.inv (a,b))

end ANNS.ChapterIII.Bumping

