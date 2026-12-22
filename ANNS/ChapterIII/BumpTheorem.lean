module

public import ANNS.ChapterIII.BumpManifold

/-! # ANNS III.2.159, 160 and 175 from a smooth strongly pseudoconvex boundary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Oka.Stein Oka.Grauert.AnalyticSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open CartanSerre
variable {U V W : Opens R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)}
variable (h : IsComplexSpace R) (m : Coherent M)
open ANNS.ChapterIII.Bumping.Support Filter
open scoped Topology ContDiff
variable (a : IsComplexManifold R)

variable {a}

theorem finite_of_bumpable (l : Bumpable (ThickModel.functions h) U)
    (k : IsCompact (closure (U : Set R.space))) {q : ℕ} (p : 0 < q) (b : Coherent M) :
    let _ := scalars M U q
    let _ := topology M U q
    FiniteDimensional ℂ (H M U q) ∧ T2Space (H M U q) := by
  obtain ⟨V,w,i,_⟩ := l.2 ⊤ (subset_univ _)
  exact finite_hausdorff h b l.1 k i w p

/-- III.2.159. The enlargement works simultaneously for all coefficients
    and all positive cohomological degrees. -/
theorem StronglyPseudoconvex.restrictions (b : StronglyPseudoconvex a U)
    (k : IsCompact (closure (U : Set R.space))) (i : closure (U : Set R.space) ⊆ W) :
    ∃ V : Opens R.space, IsCompact (closure (V : Set R.space)) ∧
      closure (V : Set R.space) ⊆ W ∧ closure (U : Set R.space) ⊆ V ∧
      ∃ e : U ≤ V, ∀ M : SheafOfModules.{0} (structureSheaf R), Coherent M →
        ∀ q : ℕ, (0 < q → Function.Surjective (restriction (example_2_31_i a) M e q)) ∧
          (1 < q → Function.Bijective (restriction (example_2_31_i a) M e q)) := by
  obtain ⟨V,w,c,z,g⟩ := (b.bumpable k).2 W i
  exact ⟨V,z,g,c,w.le,fun _ r _ =>
    ⟨surjective _ r w,bijective _ r w⟩⟩

include m in
/-- III.2.175. No restriction on the dimension of the manifold. -/
theorem StronglyPseudoconvex.finite (b : StronglyPseudoconvex a U)
    (k : IsCompact (closure (U : Set R.space))) {q : ℕ} (p : 0 < q) :
    let _ := scalars M U q
    let _ := topology M U q
    FiniteDimensional ℂ (H M U q) ∧ T2Space (H M U q) :=
  finite_of_bumpable (example_2_31_i a) (b.bumpable k) k p m

/-- III.2.160 for finite locally free coefficients. -/
theorem StronglyPseudoconvex.locally_free (b : StronglyPseudoconvex a U)
    (k : IsCompact (closure (U : Set R.space)))
    (f : Modules.FiniteLocallyFree (X := R.space.toRingedSpace) M) {q : ℕ} (p : 0 < q) :
    let _ := scalars M U q
    let _ := topology M U q
    FiniteDimensional ℂ (H M U q) ∧ T2Space (H M U q) :=
  b.finite (coherent_of_finite_locally_free (S := R.space.toRingedSpace)
    (example_2_31_i a).coherent f) k p

include m in
theorem StronglyPseudoconvex.finite_leray (b : StronglyPseudoconvex a U)
    (k : IsCompact (closure (U : Set R.space))) :
    ∃ (J : Type) (_ : Finite J) (B : J → Opens (R.restrict U).space),
      Leray (CoherentCech.sheaf (R := R.restrict U) (coeff M U)) B :=
  Bump.finite_leray (example_2_31_i a) m (b.bumpable k).1 k

variable {J : Type} [Finite J] {B : J → Opens (R.restrict U).space}

/-- III.2.160 for every finite Leray covering, including the one just built. -/
theorem StronglyPseudoconvex.quotient (b : StronglyPseudoconvex a U)
    (k : IsCompact (closure (U : Set R.space))) {q : ℕ} (p : 0 < q)
    (u : Leray (CoherentCech.sheaf (R := R.restrict U) (coeff M U)) B) :
    let g := Contraction.open_complex (example_2_31_i a) U
    let l := coherent m U
    let _ := CoherentCech.topology g l B q
    let _ := CoherentCech.cycleTopology g l B q
    let _ := topology M U q
    T2Space (CoherentCech.Classes g l B q) ∧
      Topology.IsQuotientMap (fun x : CoherentCech.Cycles g l B q =>
        CoherentCech.derived g l u q (CoherentCech.classOfCycle g l B q x)) := by
  obtain ⟨V,w,i,_⟩ := (b.bumpable k).2 ⊤ (subset_univ _)
  exact Bump.quotient (example_2_31_i a) m (b.bumpable k).1 k i w p u

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump
