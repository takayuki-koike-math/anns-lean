module

public import ANNS.ChapterII.CompactTheta
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! # ANNS III.2.159. Restriction from the union of two opens in ambient cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1240000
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

/-- The Ext restriction of II.3.118. These are the very same maps as the
    two components of mathlib's Mayer–Vietoris homomorphism. -/
abbrev restrictCoh (F : AbSheaf X) (i : U ≤ V) (n : ℕ) :
    Sheaf.H'.{0} F n V ⟶ Sheaf.H'.{0} F n U :=
  (F.cohomologyPresheaf n).map (homOfLE i).op

theorem restrictCoh_apply (i : U ≤ V) (x : ambient F V n) :
    restrictCoh F i n x = Along.restriction i x := rfl

theorem restrictCoh_comp (i : U ≤ V) (j : V ≤ W) (x : Sheaf.H'.{0} F n W) :
    restrictCoh F (i.trans j) n x = restrictCoh F i n (restrictCoh F j n x) :=
  by
    let P := F.cohomologyPresheaf n
    have t : restrictCoh F (i.trans j) n = restrictCoh F j n ≫ restrictCoh F i n :=
      P.map_comp (homOfLE j).op (homOfLE i).op
    rw [t]
    rfl

/-- The extension in one bump can even be taken to have zero restriction
    on the added piece. Only acyclicity of the overlap in degree n is used. -/
theorem lift_pair (a : Subsingleton (Sheaf.H'.{0} F n (U ⊓ V))) (x : Sheaf.H'.{0} F n U) :
    ∃ y : Sheaf.H'.{0} F n (U ⊔ V), restrictCoh F le_sup_left n y = x ∧
      restrictCoh F le_sup_right n y = 0 := by
  let S := Opens.mayerVietorisSquare U V
  let e := AddCommGrpCat.biprodIsoProd (Sheaf.H'.{0} F n U) (Sheaf.H'.{0} F n V)
  have h : (ShortComplex.mk (S.toBiprod F n) (S.fromBiprod F n)
      (S.toBiprod_fromBiprod F n)).Exact := (S.sequence_exact F n (n+1) rfl).exact 0
  have t : S.fromBiprod F n (e.inv (x,0)) = 0 := a.elim _ _
  obtain ⟨y,b⟩ := (ShortComplex.ab_exact_iff _).mp h (e.inv (x,0)) t
  change S.toBiprod F n y = e.inv (x,0) at b
  rw [S.toBiprod_apply] at b
  have d : (restrictCoh F le_sup_left n y,restrictCoh F le_sup_right n y) =
      (x,(0 : Sheaf.H'.{0} F n V)) :=
    (ConcreteCategory.bijective_of_isIso e.inv).1 b
  exact ⟨y,congrArg Prod.fst d,congrArg Prod.snd d⟩

theorem onto (a : Subsingleton (Sheaf.H'.{0} F n (U ⊓ V))) :
    Function.Surjective (restrictCoh F (le_sup_left : U ≤ U ⊔ V) n) :=
  fun x => (lift_pair a x).imp fun _ h => h.1

theorem zero_of_pair (a : Subsingleton (Sheaf.H'.{0} F n (U ⊓ V)))
    {x : Sheaf.H'.{0} F (n+1) (U ⊔ V)}
    (b : restrictCoh F (le_sup_left : U ≤ U ⊔ V) _ x = 0)
    (c : restrictCoh F (le_sup_right : V ≤ U ⊔ V) _ x = 0) : x = 0 := by
  let S := Opens.mayerVietorisSquare U V
  have h : (ShortComplex.mk (S.δ F n (n+1) rfl) (S.toBiprod F (n+1))
      (S.δ_toBiprod F n (n+1) rfl)).Exact := (S.sequence_exact F n (n+1) rfl).exact 2
  have t : S.toBiprod F (n+1) x = 0 := by
    rw [S.toBiprod_apply]
    change (AddCommGrpCat.biprodIsoProd (Sheaf.H'.{0} F (n+1) U)
      (Sheaf.H'.{0} F (n+1) V)).inv (restrictCoh F le_sup_left _ x,restrictCoh F le_sup_right _ x) = 0
    rw [b,c]
    exact map_zero _
  obtain ⟨z,d⟩ := (ShortComplex.ab_exact_iff _).mp h x t
  change S.δ F n (n+1) rfl z = x at d
  exact d.symm.trans ((congrArg (S.δ F n (n+1) rfl) (a.elim z 0)).trans (map_zero _))

theorem one_to_one (a : Subsingleton (Sheaf.H'.{0} F n (U ⊓ V)))
    (b : Subsingleton (Sheaf.H'.{0} F (n+1) V)) :
    Function.Injective (restrictCoh F (le_sup_left : U ≤ U ⊔ V) (n+1)) := by
  intro x y e
  apply sub_eq_zero.mp
  exact zero_of_pair a (by rw [map_sub,e,sub_self]) (b.elim _ _)

end ANNS.ChapterIII.Bumping

