module

public import Oka.LerayDiscretePairs
public import Oka.SupportQuotientMap

/-! Independent interpolation obstructions on a closed analytic subset or on the ambient space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Remmert SupportedFibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K : Set X} {L : Set Y} {I : Type}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M : SheafOfModules.{0} R}

theorem Sequences.infinite [Infinite I] {L : Type} [AddCommGroup L] [Module ℂ L]
    (r : Sequences A f Z E I) (w : (E → ℂ) →ₗ[ℂ] L)
    (hw : ∀ v, w v = 0 → ∀ i, v (r.left i) = v (r.right i)) : ¬FiniteDimensional ℂ L := by
  apply infinite_test (w.comp (insert r.left))
  rw [injective_iff_map_eq_zero]
  intro v hv
  funext i
  have he := hw (insert r.left v) hv i
  rw [insert_at r.inj,insert_off v (r.disjoint i)] at he
  exact he

variable (a : Atlas A) (h : E ⊆ Z) (he : Isolated E)

def relativeMap (a : Atlas A) (h : E ⊆ Z) (he : Isolated E) :
    let _ := complexModule a.scalars (kernel (SupportedFibres.restrict A h)) 1
    (E → ℂ) →ₗ[ℂ] (under (kernel (SupportedFibres.restrict A h))).H 1 :=
  let _ := sectionsModule a.scalars (QuotientSheaf A E)
  let _ := complexModule a.scalars (kernel (SupportedFibres.restrict A h)) 1
  (boundary a.scalars (SupportedFibres.row_exact A h)).comp (quotientEquiv a he).symm.toLinearMap

include he in
theorem relativeMap_zero (v : E → ℂ) (hv : relativeMap a h he v = 0) :
    ∃ t : Sec (QuotientSheaf A Z) ⊤, ∀ x : E,
      value ⟨x.val,trivial⟩ (h x.property) t = v x := by
  obtain ⟨t,ht⟩ := (boundary_zero a.scalars (SupportedFibres.row_exact A h)
    ((quotientEquiv a he).symm v)).mp hv
  refine ⟨t,fun x => ?_⟩
  rw [← restriction_value h _ x.property t]
  exact congrFun ((quotientEquiv a he).eq_symm_apply.mp ht) x

include he a

theorem relative_infinite [Infinite I] (r : Sequences A f Z E I) :
    ¬FiniteH a.scalars (kernel (SupportedFibres.restrict A h)) 1 := by
  let _ := complexModule a.scalars (kernel (SupportedFibres.restrict A h)) 1
  apply r.infinite (relativeMap a h he)
  intro v hv i
  obtain ⟨t,ht⟩ := relativeMap_zero a h he v hv
  rw [← ht,← ht]
  exact r.agree i ⊤ trivial trivial _ _ t

theorem absolute_infinite [Infinite I] (r : Sequences A f univ E I) :
    ¬FiniteH a.scalars (A.vanishingIdeal E) 1 := by
  let _ := complexModule a.scalars (A.vanishingIdeal E) 1
  apply r.infinite (obstruction a he)
  intro v hv i
  obtain ⟨s,hs⟩ := (obstruction_zero a he v).mp hv
  rw [← hs,← hs]
  have e := r.agree i ⊤ trivial trivial trivial trivial
    (action (quotientMap A univ) ⊤ s)
  exact (value_map (A := A) (E := univ) (U := ⊤) ⟨(r.left i).val,trivial⟩ trivial s).symm.trans
    (e.trans (value_map (A := A) (E := univ) (U := ⊤) ⟨(r.right i).val,trivial⟩ trivial s))
end Oka.Grauert.Leray
