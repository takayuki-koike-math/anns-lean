module

public import Oka.ForsterIdealSections

/-! The set underlying a closed subspace, including the proper image of a nonreduced space, is cut out by d + 1 sections of its actual ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension AnalyticSets
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]
variable {U : Set X}

open _root_.Oka.Grauert.Nullstellensatz First StalkRing RegularSequence SteinFactor AnalyticGerm

theorem equations_of_estimate (H : IsStein X.A) (P : ClosedIdeal X)
    (a : EstimateOn (First.unit X) P.locusᶜ k) :
    ∃ s : Fin k → Coeff X.R ⊤,
      (∀ i, s i ∈ IdealFamily.sections P.ideal) ∧ zeroSet X.T s = P.locus := by
  obtain ⟨v,h⟩ := generate_on H X.coherent (sub_coherent P X.coherent) (embed P (First.unit X))
    a (off_open P) (off_onto P X.coherent)
  let s : Fin k → Coeff X.R ⊤ := fun i => action (embed P (First.unit X)) ⊤ (v i)
  have c (i) : s i ∈ IdealFamily.sections P.ideal := embed_mem P (v i)
  refine ⟨s,c,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact by_contradiction fun t => unit_not_zero s (h x t) hx
  intro x hx i
  have e := (IdealFamily.zeros_iff X.T X.atlas P.ideal x).mp hx
  exact (eval_global X.T x (s i)).symm.trans
    ((mem_maximal X.T _).mp (e ((IdealFamily.mem_sections _).mp (c i) x)))

theorem equations_of_dimension (H : IsStein X.A) (D : Bounded X.A univ d) (P : ClosedIdeal X) :
    ∃ s : Fin (d+1) → Coeff X.R ⊤,
      (∀ i, s i ∈ IdealFamily.sections P.ideal) ∧ zeroSet X.T s = P.locus := by
  apply equations_of_estimate H P
  rw [Nat.add_comm]
  exact (estimate_of_bounded D (unit_bound X)).onSet _

theorem proper_equations_of_dimension {Y : AnalyticSpace}
    (H : IsStein Y.A) (D : Bounded Y.A univ d) (f : X ⟶ Y) (h : IsProperMap f.base) :
    ∃ s : Fin (d+1) → Coeff Y.R ⊤,
      (∀ k, Transfer.pull f.lift.σ ⊤ (s k) = 0) ∧ zeroSet Y.T s = Set.range f.base := by
  obtain ⟨s,hs,u⟩ := equations_of_dimension H D (ProperImage.ideal f h)
  refine ⟨s,fun k => ?_,u.trans (ProperImage.locus f h)⟩
  apply GermFamily.germ_ext
  intro x
  rw [map_zero]
  refine (pullAt_global f.lift x.val (s k)).symm.trans ?_
  exact ProperImage.to_kernel f x.val ((IdealFamily.mem_sections _).mp (hs k) (f.base x.val))
end Oka.Grauert.Forster
