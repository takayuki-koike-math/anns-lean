module

public import Oka.Exhaustion
public import Oka.SectionValues

/-! Realizing the actual structure and vanishing-ideal sheaves by scalar functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W : Opens D} {F : AbSheaf D}
open AnalyticSheaf


/-- Scalar sections with a prescribed zero set. Values are used only over their open. -/
structure ScalarModel (F : AbSheaf D) (Z : Set V) where
  val : ∀ {U : Opens D}, ASec F U → V → ℂ
  hol : ∀ {U : Opens D} (s : ASec F U), AnalyticOnNhd ℂ (val s) (region U)
  zero : ∀ {U : Opens D} (s : ASec F U), ∀ x ∈ region U, x ∈ Z → val s x = 0
  sub : ∀ {U : Opens D} (s t : ASec F U), ∀ x ∈ region U, val (s-t) x = val s x - val t x
  res : ∀ {U W : Opens D} (i : W ≤ U) (s : ASec F U), EqOn (val (rr F i s)) (val s) (region W)
  ext : ∀ {U : Opens D} (s t : ASec F U), EqOn (val s) (val t) (region U) → s = t
  realize : ∀ {U : Opens D} (f : V → ℂ), AnalyticOnNhd ℂ f (region U) →
    (∀ x ∈ region U, x ∈ Z → f x = 0) → ∃ s : ASec F U, EqOn (val s) f (region U)

abbrev O (D : Opens V) : AbSheaf D :=
  (restrictionComplex (E := V) D ∅).X₂

abbrev I (D : Opens V) (Z : Set D) : AbSheaf D :=
  (restrictionComplex (E := V) D Z).X₁

def scalarO (D : Opens V) : ScalarModel (O D) ∅ where
  val {U} s := functionOfSection D U s
  hol {U} s := functionOfSection_analytic D U s
  zero _ _ _ hz := False.elim hz
  sub {U} s t := by
    rintro _ ⟨x,hx,rfl⟩
    let p : U := ⟨x,hx⟩
    change functionOfSection D U (_ - _) (p.val : V) = _
    rw [functionOfSection_value,map_sub]
    exact congrArg₂ (· - ·) (functionOfSection_value D U s p).symm (functionOfSection_value D U t p).symm
  res {U W} i s := by
    rintro _ ⟨x,hx,rfl⟩
    exact (functionOfSection_value D W (rr (O D) i s) ⟨x,hx⟩).trans
      (functionOfSection_value D U s ⟨x,i hx⟩).symm
  ext {U} s t h := by
    apply section_ext_value (E := V) (D := D) (U := U)
    intro x
    exact (functionOfSection_value D U s x).symm.trans
      ((h (mem_region.mpr x.property)).trans (functionOfSection_value D U t x))
  realize {U} f hf _ := by
    refine ⟨sectionOfAnalytic D U f hf,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact functionOfSection_value D U _ ⟨x,hx⟩

def scalarI (D : Opens V) (Z : Set D) :
    ScalarModel (I D Z) (ambientSubset D Z) where
  val {U} s := (scalarO D).val (idealInclusion (E := V) D Z U s)
  hol {U} s := (scalarO D).hol _
  zero {U} s := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    have he : y = x := Subtype.ext h
    subst y
    exact (functionOfSection_value D U _ ⟨x,hx⟩).trans
      ((restriction_eq_zero_iff D Z U _).mp (idealInclusion_vanishes (E := V) D Z U s) ⟨x,hx⟩ hy)
  sub {U} s t := by
    rw [map_sub]
    exact (scalarO D).sub _ _
  res {U W} i s := by
    let u : ASec (O D) U := idealInclusion (E := V) D Z U s
    have he : (idealInclusion (E := V) D Z W (rr (I D Z) i s) : ASec (O D) W) =
        rr (O D) i u := idealInclusion_res D Z i s
    intro x hx
    exact (congrArg (fun a : ASec (O D) W => (scalarO D).val a x) he).trans
      ((scalarO D).res i u hx)
  ext {U} s t h :=
    SiteSections.kernelInclusion_injective (restrictionMorphism (E := V) D Z) U
      ((scalarO D).ext _ _ h)
  realize {U} f hf hz := by
    let s := sectionOfAnalytic D U f hf
    have hs : toSubset D Z U s = 0 := (restriction_eq_zero_iff _ _ _ _).mpr
      (fun x hx => hz _ (mem_region.mpr x.property) ⟨x.val,hx,rfl⟩)
    obtain ⟨t,ht⟩ := exists_idealSection D Z U s hs
    refine ⟨t,?_⟩
    rw [ht]
    rintro _ ⟨x,hx,rfl⟩
    exact functionOfSection_value D U s ⟨x,hx⟩

end Oka.Cartan
