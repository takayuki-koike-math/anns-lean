module

public import Oka.LerayValues

/-! Interpolation of prescribed values in the residue fibres of any coherent sheaf over a finite subset of a Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {V W : Opens Y} {p : Y} {M : SheafOfModules.{0} S}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (hM : Coherent S M)

def values (M : SheafOfModules.{0} S) (E : Set Y) :
    let _ := sectionsModule c M
    Sec M ⊤ →ₗ[ℂ] ((p : E) → space D c M p.val) :=
  let _ := sectionsModule c M
  LinearMap.pi (fun p => value D c M p.val)

include H hc hM

omit [SecondCountableTopology Y] in
theorem value_onto [SigmaCompactSpace Y] (p : Y) :
    let _ := sectionsModule c M
    Function.Surjective (value D c M p) := by
  let _ := sectionsModule c M
  obtain ⟨I,fi,g,U,hu,hg⟩ := D.compact_theoremA H hM (isCompact_singleton (x := p))
  have h := germs_generate c hg (hu (mem_singleton p))
  dsimp only
  intro x
  obtain ⟨w,hw⟩ := columns_surjective D c M p b hc _ h x
  refine ⟨∑ i, w i • g i,?_⟩
  rw [map_sum,← hw,columns,Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Function.comp_apply,germs,at_res]
  rfl

theorem values_onto {E : Set Y} (he : E.Finite) :
    let _ := sectionsModule c M
    Function.Surjective (values D c M E) := by
  let _ := sectionsModule c M
  let _ := he.fintype
  dsimp only
  intro x
  choose s hs using fun p : E => value_onto D c b hc H hM p (x p)
  choose a ha using fun p : E => (Convexity.interpolation_iff b).mp H E he.isClosed he.isDiscrete
    (fun r => if p = r then 1 else 0)
  choose t ht using fun p : E => D.global_lift H hM (a p • D.q M ⊤ (s p))
  refine ⟨∑ p, t p,?_⟩
  funext r
  change value D c M r.val (∑ p, t p) = x r
  rw [map_sum,Finset.sum_eq_single r]
  · rw [value_product D c b hc _ _ _ (ht r),ha,ite_eq_left rfl,one_smul,hs]
  · intro p _ hpr
    rw [value_product D c b hc _ _ _ (ht p),ha,ite_eq_right hpr,zero_smul]
  · exact fun h => (h (Finset.mem_univ r)).elim
end Oka.Grauert.Leray
