import ANNS.ChapterIII.ConvexSpaces

/- III.2.157 and 181. No assumption on cohomology. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Bumping
open Contraction (sublevel)
open Exhaustion
variable {R : LocRingSpC} (h : IsComplexSpace R) (m : IsComplexManifold R)
include m

example (a : StronglyOneConvex h) : HolomorphicallyConvex R :=
  Bump.convex h m a

example (a : StronglyOneConvex h) (q : ℕ) (hq : 0 < q) :
    Contraction.FiniteDegree R q :=
  Bump.andreotti_grauert h m a q hq

example (a : StronglyOneConvex h) (M : SheafOfModules.{0} (structureSheaf R)) (b : Coherent M)
    (q : ℕ) (hq : 0 < q) :
    let _ := CartanSerre.scalarModule M R.scalar q
    FiniteDimensional ℂ (CartanSerre.cohomology R M q) :=
  Bump.andreotti_grauert h m a q hq M b

example (a : StronglyOneComplete h) : SteinSpace R :=
  Bump.stein_of_complete h m a

example {v : R.space → ℝ} {b c : ℝ} (t : Bump.Tail h v b) (i : b ≤ c) :
    Runge.Approximates (ThickModel.functions h) (sublevel t.continuous c) ⊤ :=
  t.approximate h m i

end

/- III.2.183, 187 and 188. No extra finiteness or regular value hypothesis. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Bumping
open Contraction
open Exhaustion
variable {R : LocRingSpC} (h : IsComplexSpace R) (m : IsComplexManifold R)
include m

example : SteinSpace R ↔ StronglyOneComplete h := Bump.stein_iff h m

example (s : StronglyOneConvex h) : ∃ (T : LocRingSpC) (f : R ⟶ T), IsContraction f :=
  (Bump.strong_iff_contraction h m).mp s

example {Z : Set R.space} (p : Exceptional.Candidate R Z) :
    Exceptional.IsExceptional R Z ↔ StrongBasis h Z :=
  Bump.exceptional_iff h m p

example (s : StronglyOneConvex h) {v : R.space → ℝ} {b : ℝ}
    (t : Normalized h (compactLocus R) v) (i : 0 < b) :
    RossiOn h (compactLocus R) (sublevel t.continuous b) :=
  Bump.intrinsic_rossi h m s t i

example {T : LocRingSpC} {f : R ⟶ T} (p : IsContraction f) {v : R.space → ℝ} {b : ℝ}
    (t : Normalized h (exceptional f) v) (i : 0 < b)
    {M : SheafOfModules.{0} (structureSheaf (R.restrict (sublevel t.continuous b)))}
    (a : Coherent M) {q : ℕ} (k : 0 < q) :
    ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective
      (Rossi.restriction (open_complex h (sublevel t.continuous b))
        (Subtype.val ⁻¹' exceptional f) M μ q) :=
  Bump.rossi h m p t i a k

end
