module

public import Oka.StalkModel
public import Oka.LocalNakayama

/-! The actual mathlib ring stalk of a locally nilpotent analytic thickening, with explicit sections and descent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B)


abbrev presheaf (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) :
    TopCat.Presheaf RingCat.{0} (TopCat.of Y) := S.obj

abbrev stalk (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (p : Y) := ↥((presheaf S).stalk p)

abbrev germ (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (h : p ∈ U) :
    Coeff S U →+* stalk S p := ((presheaf S).germ U p h).hom

theorem restrict (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (i : V ≤ U)
    (h : p ∈ V) (s : Coeff S U) : germ S h (ρ S i s) = germ S (i h) s :=
  (presheaf S).germ_res_apply (homOfLE i) p h s

theorem repr (s : stalk S p) (h : p ∈ U) :
    ∃ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V) (a : Coeff S V), germ S hv a = s :=
  by
    obtain ⟨V,i,hv,a,ha⟩ := (presheaf S).exists_le_germ_eq s h
    exact ⟨V,i,hv,a,ha⟩

theorem common {h : p ∈ U} {k : p ∈ V} {a : Coeff S U} {b : Coeff S V}
    (e : germ S h a = germ S k b) :
    ∃ (W : Opens Y) (_ : p ∈ W) (i : W ≤ U) (j : W ≤ V), ρ S i a = ρ S j b := by
  obtain ⟨W,hw,i,j,he⟩ := (presheaf S).germ_eq p h k a b e
  exact ⟨W,hw,i.le,j.le,he⟩

theorem vanishes {h : p ∈ U} {a : Coeff S U} (e : germ S h a = 0) :
    ∃ (V : Opens Y) (_ : p ∈ V) (i : V ≤ U), ρ S i a = 0 := by
  obtain ⟨V,hv,i,j,he⟩ := common (e.trans (map_zero (germ S h)).symm)
  exact ⟨V,hv,i,he.trans (map_zero _)⟩

theorem pair (x y : stalk S p) :
    ∃ (U : Opens Y) (h : p ∈ U) (a b : Coeff S U), germ S h a = x ∧ germ S h b = y :=
  StalkModel.common_section (presheaf S) p x y

abbrev ring (p : Y) : CommRing (stalk S p) :=
  { (inferInstance : Ring (stalk S p)) with
    mul_comm := by
      intro x y
      obtain ⟨U,h,a,b,rfl,rfl⟩ := pair x y
      rw [← map_mul,← map_mul,D.comm a b] }

abbrev global (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (p : Y) :
    Coeff S ⊤ →+* stalk S p := germ S (show p ∈ (⊤ : Opens Y) from trivial)

abbrev reduce (p : Y) : stalk S p →+* stalk B.R p :=
  ((TopCat.Presheaf.stalkFunctor RingCat.{0} (X := TopCat.of Y) p).map D.π.hom).hom

theorem reduce_germ (h : p ∈ U) (s : Coeff S U) :
    reduce D p (germ S h s) = germ B.R h (D.map U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U p h D.π.hom s

theorem reduce_onto (p : Y) : Function.Surjective (reduce D p) := by
  intro x
  obtain ⟨U,_,h,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨V,i,hv,t,ht⟩ := D.onto s p h
  change D.map V t = _ at ht
  exact ⟨germ S hv t,by rw [reduce_germ,ht,restrict]⟩
end Oka.Grauert.StalkRing
