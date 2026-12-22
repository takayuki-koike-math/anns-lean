module

public import ANNS.ChapterIII.GrauertConvexity
public import ANNS.ChapterIII.SteinStrongComplete
public import ANNS.ChapterIII.StrongNeighbourhoods
public import ANNS.ChapterIII.ComplexOpen

/-! # ANNS III.2.182–183 and 187. Contraction and exceptionality from strong 1-convexity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1840000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}

open Oka.Stein Oka.Grauert.Leray
open ANNS.ChapterIII.Bumping ANNS.ChapterIII.Bumping.Support
open Exceptional Contraction Exhaustion Plurisubharmonic.Space
variable {v : R.space → ℝ} {a b c : ℝ} {q : ℕ}
variable (h : IsComplexSpace R) (m : IsComplexManifold R)
variable {Z : Set R.space} {V : Opens R.space} {f : R ⟶ T}
include m

theorem strong_iff_first : StronglyOneConvex h ↔ FiniteDegree R 1 :=
  ⟨fun s => andreotti_grauert h m s 1 zero_lt_one,strong_of_first h m⟩

/-- The assertion after III.2.157, in both directions on manifolds. -/
theorem stein_iff : SteinSpace R ↔ StronglyOneComplete h :=
  ⟨complete_of_stein h,stein_of_complete h m⟩

/-- III.2.182, for the original exhaustion hypothesis. -/
theorem equal_values (s : StronglyOneConvex h) (x : R.space) :
    IsCompact (equalValues R x) ∧ AnalyticSubset R (equalValues R x) ∧
      IsConnected (equalValues R x) :=
  Contraction.fibre h (Components.manifold_reduced m) (convex h m s) x

/-- III.2.183, including the isomorphism of ringed spaces outside
    the compact analytic set and its intrinsic characterization. -/
theorem contraction (s : StronglyOneConvex h) :
    ∃ (T : LocRingSpC) (f : R ⟶ T) (p : IsContraction f),
      Function.Surjective f.val.base ∧ (∀ y, IsConnected (f.val.base ⁻¹' {y})) ∧
      IsCompact (exceptional f) ∧ AnalyticSubset R (exceptional f) ∧
      IsComplexSpace (vanishing R (exceptional f)).object ∧
      Reduced (vanishing R (exceptional f)).object ∧
      (∀ Z ∈ Components.components R (exceptional f), 0 < Dimension.dim (vanishing R Z).object) ∧
      (∀ x ∈ exceptional f, connectedComponentIn (exceptional f) x =
        f.val.base ⁻¹' {f.val.base x}) ∧
      exceptional f = compactLocus R ∧
      ∃ e : R.restrict p.exterior ≅ T.restrict p.ordinary,
        e.hom ≫ LocRingSpC.inclusion T p.ordinary = LocRingSpC.inclusion R p.exterior ≫ f :=
  Contraction.contraction m ((strong_iff_first h m).mp s)

theorem strong_iff_contraction :
    StronglyOneConvex h ↔ ∃ (T : LocRingSpC) (f : R ⟶ T), IsContraction f := by
  refine ⟨fun s => contract m ((strong_iff_first h m).mp s),?_⟩
  rintro ⟨T,f,p⟩
  obtain ⟨u,g,_⟩ := rossi_of_contraction h (Components.manifold_reduced m) p
  exact g.convex p.compact

theorem degree_one_near : DegreeOneNear h Z :=
  fun U _ s => (strong_iff_first (open_complex h U) (example_2_3_open m U)).mp s

/-- III.2.187, with both directions and no external finiteness hypothesis. -/
theorem exceptional_iff (p : Candidate R Z) :
    IsExceptional R Z ↔ StrongBasis h Z :=
  Exhaustion.criterion h m p (degree_one_near h m)

theorem intrinsic_basis (s : StronglyOneConvex h) :
    RossiBasis h (compactLocus R) :=
  rossi_intrinsic h m ((strong_iff_first h m).mp s)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump
