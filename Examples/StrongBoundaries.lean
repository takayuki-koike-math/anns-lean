import ANNS.ChapterIII.StrongBoundaries

/- III.2.158. The whole chain can be localized inside a product tube. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Bumping

variable {R : LocRingSpC} {a : IsComplexManifold R} {U W : Opens R.space}

example (b : Bump.StronglyPseudoconvex a U) (k : IsCompact (closure (U : Set R.space)))
    (n : (frontier (U : Set R.space)).Nonempty) (i : closure (U : Set R.space) ⊆ W) :
    ∃ v : R.space → ℝ, Support.StrictDefiner (Bump.functions a) v U ∧
      ∃ (T : Collar.Tube (Bump.functions a) v U W) (N : ℕ) (Ω B : ℕ → Opens R.space),
        Bump.Expansion a U T.L W N Ω B ∧ 0 < N :=
  b.bumping k n i

variable {v : R.space → ℝ} (T : Collar.Tube (Bump.functions a) v U W)

example (x : frontier (U : Set R.space)) (t : Ioo (-T.width) T.width) :
    v (T.param (x,t)).val = t.val := T.height x t

example : frontier (U : Set R.space) = {x | x ∈ T.L ∧ v x = 0} ∧
    (U : Set R.space) ∩ (T.L : Set R.space) = {x | x ∈ T.L ∧ v x < 0} := T.formula_207

example (x : T.L) :
    T.ambient.symm (x.val,0) = ((T.param.symm x).1.val,(T.param.symm x).2.val) :=
  (T.inverse x).2.1

end

/- III.2.158 and III.2.159. An arbitrary open set around the boundary may be prescribed. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

variable {R : LocRingSpC} {a : IsComplexManifold R} {U L W : Opens R.space}
    {M : SheafOfModules.{0} (structureSheaf R)} (m : Coherent M)

example (b : Bump.StronglyPseudoconvex a U) (k : IsCompact (closure (U : Set R.space)))
    (i : closure (U : Set R.space) ⊆ W) (u : frontier (U : Set R.space) ⊆ L) :
    ∃ (N : ℕ) (Ω B : ℕ → Opens R.space), Bump.Expansion a U L W N Ω B :=
  b.expand k i u

variable {N : ℕ} {Ω B : ℕ → Opens R.space} (e : Bump.Expansion a U L W N Ω B)

include e in
example {j : ℕ} (hj : j < N) :
    Bump.StronglyPseudoconvex a (Ω (j+1)) ∧
    Exhaustion.StronglyOneComplete (Contraction.open_complex (example_2_31_i a) (Ω j ⊓ B j)) ∧
    Exhaustion.StronglyOneComplete (Contraction.open_complex (example_2_31_i a) (Ω (j+1) ⊓ B j)) :=
  ⟨e.boundary _ hj,e.complete j hj⟩

include m in
example {j : ℕ} (hj : j < N) (q : ℕ) :
    Function.Bijective (Bump.restriction (example_2_31_i a) M (e.step j hj).le (q+2)) :=
  (e.restriction_step m j hj (q+2)).2 (by omega)

include m in
example : Function.Surjective (Bump.restriction (example_2_31_i a) M e.all.le 1) :=
  (e.restriction_final m 1).1 (by decide)

end

/- III.2.159, III.2.160, III.2.175. Only the local defining equations are supplied. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

variable {R : LocRingSpC} {a : IsComplexManifold R} {U W : Opens R.space}
    {M : SheafOfModules.{0} (structureSheaf R)} (m : Coherent M)
    (b : Bump.StronglyPseudoconvex a U) (k : IsCompact (closure (U : Set R.space)))

include b k in
example (i : closure (U : Set R.space) ⊆ W) :
    ∃ V : Opens R.space, IsCompact (closure (V : Set R.space)) ∧
      closure (V : Set R.space) ⊆ W ∧ closure (U : Set R.space) ⊆ V ∧
      ∃ e : U ≤ V, ∀ M : SheafOfModules.{0} (structureSheaf R), Coherent M →
        ∀ q : ℕ, (0 < q → Function.Surjective (Bump.restriction (example_2_31_i a) M e q)) ∧
          (1 < q → Function.Bijective (Bump.restriction (example_2_31_i a) M e q)) :=
  b.restrictions k i

include m b k in
example {q : ℕ} (p : 0 < q) :
    let _ := Bump.scalars M U q
    let _ := Bump.topology M U q
    FiniteDimensional ℂ (Bump.H M U q) ∧ T2Space (Bump.H M U q) :=
  b.finite m k p

include b k in
example (f : Modules.FiniteLocallyFree (X := R.space.toRingedSpace) M) :
    let _ := Bump.scalars M U 1
    let _ := Bump.topology M U 1
    FiniteDimensional ℂ (Bump.H M U 1) ∧ T2Space (Bump.H M U 1) :=
  b.locally_free k f (by decide)

include m b k in
example : ∃ (J : Type) (_ : Finite J) (B : J → Opens (R.restrict U).space),
    OrderedCech.Leray (CoherentCech.sheaf (R := R.restrict U) (Bump.coeff M U)) B :=
  b.finite_leray m k

end
