module

public import Oka.SubspaceLift
public import Oka.RestrictionRightExact

/-! At a subspace point, the coefficients of a relation lift to a genuine ambient relation at the stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable {J : Type} [Fintype I] [Fintype J] {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}

theorem equation_value (k : P ≤ cut E U) (x : P) (a : Row (B.induced E).R I P)
    (ha : Equation (sheaf D c M E) (columnsOn D c E s) k a) :
    let _ := StalkRing.ring D x.val.val
    let _ := structureAt c M x.val.val
    Components.columns (along D E x.val.val) (germs c s (show x.val.val ∈ U from k x.property))
      (fun j => coefficient D x (a j)) = 0 := by
  let _ := StalkRing.ring D x.val.val
  let _ := structureAt c M x.val.val
  dsimp only
  rw [Components.columns,Fintype.linearCombination_apply]
  have w := congrArg (value D c (M := M) x)
    (show ∑ j, a j • rst (sheaf D c M E) k (columnsOn D c E s j) = 0 from ha)
  simp only [map_zero,map_sum,value_smul,value_res] at w
  exact w

theorem kernel_lift (hs : Generates M s) (hp : p.val ∈ U) (a : I → stalk S p.val)
    (h : let _ := structureAt c M p.val
         project D c M p (combine c s hp a) = 0) :
    ∃ z : I → stalk S p.val, combine c s hp z = 0 ∧ toStalk D p ∘ z = toStalk D p ∘ a := by
  let _ := StalkRing.ring D p.val
  let _ := structureAt c M p.val
  have d : combine c s hp a ∈
      RingHom.ker (toStalk D p) • (⊤ : Submodule (stalk S p.val) (ComplexStalk.G c M p.val)) := by
    rw [kernel_eq]
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  exact lift_relation (combine c s hp) (Components.germs_onto c s hs hp) (toStalk D p) a d

theorem relation_lift (hs : Generates M s) (k : P ≤ cut E U)
    (hp : p ∈ P) (a : Row (B.induced E).R I P)
    (ha : Equation (sheaf D c M E) (columnsOn D c E s) k a) :
    ∃ z : I → stalk S p.val,
      combine c s (show p.val ∈ U from k hp) z = 0 ∧
        toStalk D p ∘ z = germ (B.induced E).R hp ∘ a := by
  let _ := StalkRing.ring D p.val
  let _ := structureAt c M p.val
  have u : p.val ∈ U := k hp
  choose b hb using fun j => onto D p (germ (B.induced E).R hp (a j))
  have e (j : I) : coefficient D (⟨p,hp⟩ : P) (a j) =
      Ideal.Quotient.mk (along D E p.val) (b j) :=
    (iso D p).symm_apply_eq.mpr ((hb j).symm.trans (iso_mk D p _).symm)
  have k' := equation_value D c k (⟨p,hp⟩ : P) a ha
  have w : (fun j => coefficient D (⟨p,hp⟩ : P) (a j)) =
      Ideal.Quotient.mk (along D E p.val) ∘ b := funext e
  dsimp only at k'
  rw [w,columns_lift] at k'
  obtain ⟨l,hl,r⟩ := kernel_lift D c (p := p) hs u b k'
  exact ⟨l,hl,r.trans (funext hb)⟩
end Oka.Grauert.Restriction

