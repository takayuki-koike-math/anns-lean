module

public import ANNS.ChapterIII.RossiQuotient

/-! # ANNS III.2.188. Injectivity of (223) for proper modifications of Stein spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Rossi

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open ThickModel
open Oka.Grauert (moduleSupport)
open Oka.Grauert.IdealFamily

open scoped Topology
variable {M : SheafOfModules.{0} (structureSheaf R)}

variable {E : Set T.space}

theorem derived {L : SheafOfModules.{0} (structureSheaf R)} (u : M ⟶ L) (q : ℕ)
    (d : Function.Injective (Sheaf.H.map (Oka.Grauert.Canonical.mapAb u) q)) :
    Function.Injective ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).map u) := by
  intro x y e
  apply (Underlying.compare M q).injective
  apply d
  exact (Underlying.compare_natural u q x).symm.trans
    ((congrArg (Underlying.compare L q) e).trans (Underlying.compare_natural u q y))

/-- Rossi's injectivity for every coherent module on a proper modification
    of a Stein space at finitely many points. Finiteness of the other fibres suffices. -/
theorem injective (h : IsComplexSpace R) (k : IsComplexSpace T)
    (s : SteinSpace T) (f : R ⟶ T) (t : IsProperMap f.val.base)
    (e : E.Finite) (b : ∀ y ∉ E, (f.val.base ⁻¹' {y}).Finite)
    (m : Coherent M) {q : ℕ} (hq : 0 < q) :
    ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective
      (restriction h (f.val.base ⁻¹' E) M μ q) := by
  let g := OkaSpace.holomorphic h k f
  obtain ⟨N,hN,d⟩ := ANNS.ChapterIII.Rossi.injective (f := g) (M := M)
    t (s.oka k) ((coherent_iff_oka _).mp m) e
    (fun y hy => (b y hy).subset inter_subset_right) hq
  refine ⟨N,hN,fun μ hμ => derived (toQuotient h (f.val.base ⁻¹' E) M μ) q ?_⟩
  unfold toQuotient
  rw [family_eq _ _ h]
  exact d μ hμ

theorem modification (h : IsComplexSpace R) (k : IsComplexSpace T)
    (s : SteinSpace T) (f : R ⟶ T) (t : IsProperMap f.val.base) (e : E.Finite)
    (b : InjOn f.val.base (f.val.base ⁻¹' E)ᶜ) (m : Coherent M) {q : ℕ} (hq : 0 < q) :
    ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective
      (restriction h (f.val.base ⁻¹' E) M μ q) := by
  apply injective h k s f t e _ m hq
  intro y hy
  apply Set.Subsingleton.finite
  intro x hx z hz
  change f.val.base x = y at hx
  change f.val.base z = y at hz
  exact b (show f.val.base x ∉ E by rwa [hx]) (show f.val.base z ∉ E by rwa [hz])
    (hx.trans hz.symm)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Rossi
