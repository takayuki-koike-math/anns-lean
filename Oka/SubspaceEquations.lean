module

public import Oka.RestrictionRightExact

/-! A relation matrix can be checked at the stalks. Coefficients and their finitely many equations lift to a common neighbourhood. -/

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

theorem equal_rows {x : Y} (hx : x ∈ U) (r a : Row S I U)
    (h : ∀ j, germ S hx (r j) = germ S hx (a j)) :
    ∃ (W : Opens Y) (i : W ≤ U), x ∈ W ∧ ∀ j, ρ S i (r j) = ρ S i (a j) := by
  choose V hv i e using fun j =>
    StalkRing.vanishes (show germ S hx (r j - a j) = 0 by rw [map_sub,h,sub_self])
  obtain ⟨W,k,hw,l⟩ := refine_all hx hv
  refine ⟨W,k,hw,fun j => ?_⟩
  have t := congrArg (ρ S (l j)) (e j)
  rw [Transfer.rr,map_zero,map_sub] at t
  exact sub_eq_zero.mp t

theorem unpack {x : Y} (j : W ≤ V) (hx : x ∈ W) (a : Row S I W)
    (e : ∃ d : J → stalk S x, ∀ u,
      (∑ l, d l * germ S (j hx) (t l u)) = germ S hx (a u)) :
    ∃ (T : Opens Y) (k : T ≤ W), x ∈ T ∧ ∃ d : Row S J T,
      ∀ u, (∑ l, d l * ρ S (k.trans j) (t l u)) = ρ S k (a u) := by
  obtain ⟨d,hd⟩ := e
  obtain ⟨A,k,ha,g,hg⟩ := Locality.represent_family d hx
  let r : Row S I A := fun u => ∑ l, g l * ρ S (k.trans j) (t l u)
  have er (u : I) : germ S ha (r u) = germ S ha (ρ S k (a u)) := by
    simp only [r,map_sum,map_mul,hg,StalkRing.restrict,hd]
  obtain ⟨T,l,ht,f⟩ := equal_rows ha r (fun u => ρ S k (a u)) er
  refine ⟨T,l.trans k,ht,fun j => ρ S l (g j),fun u => ?_⟩
  simpa only [r,map_sum,map_mul,Transfer.rr] using f u
end Oka.Grauert.Restriction
