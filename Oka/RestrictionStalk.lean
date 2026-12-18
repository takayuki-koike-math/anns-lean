module

public import Oka.RestrictionAdjunction

/-! At every point the stalk of the restricted sheaf is exactly the quotient module. The proof uses local representatives and the actual stalk functor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

abbrev comparison (M : SheafOfModules.{0} S) (p : E) :=
  let _ := structureAt c M p.val
  let _ := structureAt (inducedScalars D c E) (sheaf D c M E) p
  descend D c (unit D c M E) p

theorem comparison_germ (hp : p.val ∈ U) (s : Sec M U) :
    comparison D c M p (atPoint D c (p := p) hp s) =
      ComplexStalk.germ (inducedScalars D c E) (sheaf D c M E)
        (show p ∈ cut E U from hp) (restrict D c E s) :=
  descend_germ D c (unit D c M E) hp s

theorem comparison_value (hp : p ∈ P) (s : Sec (sheaf D c M E) P) :
    comparison D c M p (value D c (⟨p,hp⟩ : P) s) =
      ComplexStalk.germ (inducedScalars D c E) (sheaf D c M E) hp s := by
  obtain ⟨Q,i,q,U,j,t,h⟩ := local_rep D c s hp
  rw [← ComplexStalk.at_res _ i q,← value_res D c i (⟨p,q⟩ : Q),h,
    value_res,value_restrict,comparison_germ,ComplexStalk.at_res]

theorem comparison_bijective (M : SheafOfModules.{0} S) (p : E) :
    Function.Bijective (comparison D c M p) := by
  let _ := structureAt c M p.val
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v h
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨U,_,hp,s,rfl⟩ := ComplexStalk.repr x (show p.val ∈ (⊤ : Opens Y) from trivial)
    change comparison D c M p (atPoint D c (p := p) hp s) = 0 at h
    rw [comparison_germ] at h
    obtain ⟨Q,hq,i,e⟩ := ComplexStalk.vanishes h
    have z := congrArg (value D c (M := M) (⟨p,hq⟩ : Q)) e
    rw [value_res,value_restrict,map_zero] at z
    exact z
  · intro y
    obtain ⟨P,_,hp,s,rfl⟩ := ComplexStalk.repr y (show p ∈ (⊤ : Opens E) from trivial)
    exact ⟨_,comparison_value D c hp s⟩
end Oka.Grauert.Restriction
