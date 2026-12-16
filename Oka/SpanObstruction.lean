module

public import Oka.StalkBasis
public import Oka.LocalAnalyticSets

/-! The locus where a section germ lies outside the span of a fixed finite tuple is analytic locally. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable {M p} {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}


def outside (s : I → Sec M U) (x : Sec M U) : Set Y :=
  {p | ∃ hp : p ∈ U, ComplexStalk.germ c M hp x ∉ Set.range (combine c s hp)}

abbrev prepend (s : I → Sec M U) (x : Sec M U) (o : Option I) : Sec M U := o.elim x s

include D b in
theorem outside_eq (s : I → Sec M U) (x : Sec M U) {r : J → Row S (Option I) V}
    (hr : Relators (prepend s x) i r) (hp : p ∈ V) :
    p ∈ outside c s x ↔ ∀ l, B.ev ⟨p,hp⟩ (D.map V (r l none)) = 0 := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  constructor
  · rintro ⟨_,h⟩ l
    by_contra hn
    let z := rows r hp l
    have hu : IsUnit (z none) := (unit_iff D b _).mpr
      (fun he => hn ((eval_germ D hp (r l none)).symm.trans he))
    obtain ⟨a,ha⟩ := hu.exists_left_inv
    have e := row_zero c hr hp l
    rw [combine,Fintype.linearCombination_apply,Fintype.sum_option] at e
    have he : z none • ComplexStalk.germ c M (i hp) x +
        combine c s (i hp) (z ∘ some) = 0 := e
    apply h
    refine ⟨(-a) • (z ∘ some),?_⟩
    rw [map_smul,neg_smul,eq_neg_of_add_eq_zero_right he,smul_neg,neg_neg,← mul_smul,ha,one_smul]
  · refine fun h => ⟨i hp,?_⟩
    rintro ⟨a,ha⟩
    let z : Option I → stalk S p := fun o => o.elim (-1) a
    have e : combine c (prepend s x) (i hp) z = 0 := by
      rw [combine,Fintype.linearCombination_apply,Fintype.sum_option]
      change (-1 : stalk S p) • ComplexStalk.germ c M (i hp) x + combine c s (i hp) a = 0
      rw [ha,neg_one_smul,neg_add_cancel]
    obtain ⟨w,hw⟩ := decompose c hr hp z e
    have he := congrArg (StalkRing.eval D p) (hw none)
    simp only [map_sum,map_mul,rows,Function.comp_apply,eval_germ,h,mul_zero,
      Finset.sum_const_zero] at he
    change 0 = StalkRing.eval D p (-1) at he
    rw [map_neg,map_one] at he
    exact one_ne_zero (neg_eq_zero.mp he.symm)

include D b in
theorem outside_equations (hM : Coherent S M) (s : I → Sec M U) (x : Sec M U) (hp : p ∈ U) :
    EquationsAt B (outside c s x) p := by
  obtain ⟨V,i,hv,J,fJ,r,hr⟩ := relators hM (prepend s x) hp
  exact ⟨V,hv,J,fJ,fun l => D.map V (r l none),fun y => outside_eq D c b s x hr y.property⟩

end Oka.Grauert.LocalRank
