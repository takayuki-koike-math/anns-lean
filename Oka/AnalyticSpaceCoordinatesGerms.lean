module

public import Oka.AnalyticSpaceCoordinatesAffine

/-! Substitution and uniqueness of complex local homomorphisms out of an affine stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm AnalyticEvaluation SteinFactor Cartan


namespace Coordinates
variable {X Y Z W : AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}
variable {I : Type} [Fintype I]

variable {p : affine I} {x : U} {u : U → I → ℂ}

theorem substitute (a : Atlas A) (h : VectorHol A x u) (e : u x = p.val) :
    ∃ φ : baseStalk (O I) p →+* baseStalk A x,
      (∀ (s : baseStalk (O I) p) (f : affine I → ℂ), Rep (O I) s f →
        Rep A (φ s) (fun t => f (point (u t)))) ∧
      (∀ z, φ (scalar (euclidean_atlas I) p z) = scalar a x z) ∧
      ∀ i, φ (axis p i) = value A x (fun t => u t i) := by
  have k : ContinuousAt u x := continuousAt_pi.mpr fun i =>
    (show Hol A x (fun t => u t i) from h (ContinuousLinearMap.proj i)).continuousAt
  let j := fun y => point (u y)
  have c : ContinuousAt j x := (show Continuous (point (I := I)) from
    continuous_id.subtype_mk _).continuousAt.comp k
  have q : j x = p := Subtype.ext e
  have r (f : affine I → ℂ) (w : Hol (O I) p f) : Hol A x (f ∘ j) := by
    obtain ⟨F,hF,l⟩ := ((model p).represent f).mp w
    have b : Tendsto j (𝓝 x) (𝓝 p) := q ▸ (show Tendsto j (𝓝 x) (𝓝 (j x)) from c)
    exact (AnalyticEvaluation.compose a h (e.symm ▸ hF)).congr (b.eventually l.symm)
  obtain ⟨φ,t,_⟩ := substitution c q r
  exact ⟨φ,t,fun z => (t _ _ (rep_const (euclidean_atlas I) z)).unique (rep_const a z),
    fun i => (value_eq (t _ _ (rep_axis p i))).symm⟩

theorem unique {x : X} (φ ψ : baseStalk (O I) p →+* X.LocalRing x)
    (a : ∀ z, φ (scalar (euclidean_atlas I) p z) = X.scalarAt x z)
    (b : ∀ z, ψ (scalar (euclidean_atlas I) p z) = X.scalarAt x z)
    (h : ∀ i, φ (axis p i) = ψ (axis p i))
    (q : ∀ i, X.residue x (ψ (axis p i)) = p.val i) : φ = ψ := by
  let v := fun i => axis p i - scalar (euclidean_atlas I) p (p.val i)
  refine determined φ ψ (maximal X.T x) (AnalyticPair.maximal_proper X.T x) v ?_ ?_ ?_
  · intro s
    obtain ⟨z,t⟩ := generate p s
    exact ⟨_,(a z).trans (b z).symm,t⟩
  · intro i
    unfold v
    rw [map_sub,map_sub,h,a,b]
  intro i
  change X.residue x (ψ (axis p i - scalar (euclidean_atlas I) p (p.val i))) = 0
  rw [map_sub,b,map_sub,q,residue_scalar,sub_self]
end Coordinates
end Oka.Grauert.AnalyticSpace
