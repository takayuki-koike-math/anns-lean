module

public import Oka.AnalyticPullbackStalk

/-! Infinitesimal universal property at a point of the analytic pullback. No choice of bases for jets is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)
variable (p : space u v a c) {D : Type} [CommRing D]

theorem compatible :
    Compatible u v a c p (fromFirst u v a c b p) (fromSecond u v a c b p) :=
  (compatible_ker u v a c p (quotient u v a c b p)
    (fun s => (fromFirst_eq u v a c b p s).symm)
    (fun s => (fromSecond_eq u v a c b p s).symm)).mp (quotient_kernel u v a c b p).ge

theorem extend (α : baseStalk A p.val.1 →+* D) (β : baseStalk C p.val.2 →+* D)
    (h : Compatible u v a c p α β) {n : ℕ}
    (k : ProductGerm.maximalAt C p.val.2 ^ n ≤ RingHom.ker β) :
    ∃! θ : ringAt u v a c p →+* D, (∀ s, θ (fromFirst u v a c b p s) = α s) ∧
      ∀ t, θ (fromSecond u v a c b p t) = β t := by
  let Q := quotient u v a c b p
  have sur : Function.Surjective Q := quotient_surjective u v a c b p
  obtain ⟨ψ,⟨l,w⟩,uniq⟩ := ProductGerm.extension a c α β (scalar_eq u v a c b p h) k
  have eq : RingHom.ker Q ≤ RingHom.ker ψ :=
    (quotient_kernel u v a c b p).le.trans ((compatible_ker u v a c p ψ l w).mpr h)
  let q := Q.liftOfSurjective sur ⟨ψ,eq⟩
  have r : q.comp Q = ψ := RingHom.liftOfSurjective_comp Q sur ⟨ψ,eq⟩
  refine ⟨q,⟨fun s => ?_,fun t => ?_⟩,?_⟩
  · rw [fromFirst_eq]
    exact (DFunLike.congr_fun r _).trans (l s)
  · rw [fromSecond_eq]
    exact (DFunLike.congr_fun r _).trans (w t)
  rintro θ ⟨hl,hw⟩
  have e : θ.comp Q = ψ := uniq _ ⟨fun s =>
    (congrArg θ (fromFirst_eq u v a c b p s).symm).trans (hl s),fun t =>
    (congrArg θ (fromSecond_eq u v a c b p t).symm).trans (hw t)⟩
  apply RingHom.ext
  intro y
  obtain ⟨z,rfl⟩ := sur y
  exact DFunLike.congr_fun (e.trans r.symm) z
end Oka.Grauert.AnalyticPullback
