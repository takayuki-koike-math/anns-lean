module

public import ANNS.ChapterIII.RemmertReduced
public import ANNS.ChapterIII.RossiRestriction

/-! # ANNS III.2.183. The proper contraction, direct image and biholomorphism on the complement -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open SteinFactorization
variable {f : R ⟶ T} (h : IsComplexSpace R)

def exceptionalValues (f : R ⟶ T) : Set T.space :=
  {y | (f.val.base ⁻¹' {y}).Infinite}

def exceptional (f : R ⟶ T) : Set R.space := f.val.base ⁻¹' exceptionalValues f

structure IsContraction (f : R ⟶ T)  : Prop extends IsReduction f where
  normal : Normalization.NormalSpace T
  finite : (exceptionalValues f).Finite

theorem manifold_normal (a : IsComplexManifold R) : Normalization.NormalSpace R :=
  let k := example_2_31_i a
  let r := Components.manifold_reduced a
  fun x => (Normalization.normal_point_iff k r x).mpr
    (Oka.Grauert.Normalize.regular_normal (Normalization.of_smooth k r (a.chart x)))

theorem contract (a : IsComplexManifold R) (d : FiniteDegree R 1) :
    ∃ (T : LocRingSpC) (f : R ⟶ T), IsContraction f := by
  let k := example_2_31_i a
  let r := Components.manifold_reduced a
  obtain ⟨T,f,p,_,n⟩ := remmert k r (convex k r d)
  exact ⟨T,f,p,n (manifold_normal a),
    (criterion k p.complex p.stein f p.proper).mp (all_positive k r d)⟩

namespace IsContraction
variable (p : IsContraction f)
include p

theorem compact : IsCompact (exceptional f) :=
  p.proper.isCompact_preimage p.finite.isCompact

include h in
theorem analytic : AnalyticSubset R (exceptional f) :=
  Rossi.exceptional_analytic h p.complex f p.finite

def ordinary (p : IsContraction f) : Opens T.space :=
  ⟨(exceptionalValues f)ᶜ,by
    let := p.complex.hausdorff
    exact p.finite.isClosed.isOpen_compl⟩

def exterior (p : IsContraction f) : Opens R.space :=
  (Opens.map f.val.base).obj p.ordinary

include h in
theorem outside :
    ∃ e : R.restrict p.exterior ≅ T.restrict p.ordinary,
      e.hom ≫ LocRingSpC.inclusion T p.ordinary = LocRingSpC.inclusion R p.exterior ≫ f :=
  isomorphism h p.complex f p.exterior p.ordinary (fun _ => Iff.rfl)
    p.toIsReduction (fun _ hy => not_not.mp hy)

include h in
theorem rossi {V : Opens R.space} (r : Reduced R) (v : exceptional f ⊆ (V : Set R.space))
    (d : FiniteDegree (R.restrict V) 1)
    {M : SheafOfModules.{0} (structureSheaf (R.restrict V))} (m : Coherent M)
    {q : ℕ} (hq : 0 < q) :
    ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective
      (Rossi.restriction (open_complex h V) (Subtype.val ⁻¹' exceptional f) M μ q) :=
  rossi_of_first h p.toIsReduction (fun _ hy => not_not.mp hy) v r p.finite d m hq
end IsContraction

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction
