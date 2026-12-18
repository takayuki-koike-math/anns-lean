module

public import Oka.ForsterHadamard

/-! In the ambient coordinate domain a vanishing first jet lies in the square of the maximal ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace AnalyticSpace.Coordinates SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {V W : Opens (Coordinates.space I)} {U : Opens X}

namespace First
open AnalyticGerm

theorem germ_square {p : affine I} {s : (Coordinates.space I).LocalRing p}
    {f : (I → ℂ) → ℂ} (hf : AnalyticAt ℂ f p.val)
    (h : Rep (O I) s (fun z => f z.val))
    (e : f p.val = 0) (d : ∀ i : I, fderiv ℂ f p.val (Pi.single i 1) = 0) :
    s ∈ IsLocalRing.maximalIdeal ((Coordinates.space I).LocalRing p) ^ 2 := by
  obtain ⟨c,hc,l,k⟩ := hadamard hf
  have a (i : I) : Normalize.Hol (O I) p (fun z => c i z.val) :=
    ((Coordinates.model p).represent _).mpr ⟨c i,hc i,EventuallyEq.rfl⟩
  choose t ht using fun i => of_hol (a i)
  let w := fun i => Coordinates.axis p i - scalar (euclidean_atlas I) p (p.val i)
  have hw (i : I) : Rep (O I) (w i) (fun z => z.val i - p.val i) :=
    (Coordinates.rep_axis p i).sub (rep_const (euclidean_atlas I) (p.val i))
  have q : s = ∑ i, t i * w i := by
    refine Rep.unique h ((rep_sum Finset.univ (fun i _ => (ht i).mul (hw i))).congr ?_)
    exact Eventually.of_forall fun z => (l z.val).symm.trans (by rw [e,sub_zero])
  rw [q,pow_two]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul ?_ ?_
  · exact (maximal_iff (X := Coordinates.space I) p (t i)).mpr ((ht i).eval.trans ((k i).trans (d i)))
  · exact (maximal_iff (X := Coordinates.space I) p (w i)).mpr ((hw i).eval.trans (sub_self _))

end First
end Oka.Grauert.Forster
