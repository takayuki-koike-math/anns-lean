module

public import ANNS.ChapterIII.BumpSublevels

/-! # ANNS III.2.181 and 188. Uniform statements for strongly 1-convex manifolds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1490000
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

open ANNS.ChapterIII.Bumping.Support
open Contraction (sublevel)
open Exhaustion (Exhausts)
open Plurisubharmonic.Space
variable {v : R.space → ℝ} {a b c : ℝ} {q : ℕ}
open Exhaustion
variable (r : IsComplexManifold R)

/-- The part of an exhaustion used by the continuation argument.
    No restriction on the potential below the initial height. -/
structure Tail {R : LocRingSpC} (h : IsComplexSpace R) (v : R.space → ℝ) (a : ℝ) : Prop where
  continuous : Continuous v
  exhausts : Exhausts v
  strict : ∀ x, a ≤ v x → CkStrictAt (ThickModel.functions h) 2 v x

theorem tail_of_convex (s : StronglyOneConvex h) :
    ∃ (v : R.space → ℝ) (a : ℝ), Tail h v a := by
  obtain ⟨u,l,e,L,k,b⟩ := s
  have d : Continuous u := continuous_iff_continuousAt.mpr fun x => CkAt.cont (l x trivial)
  obtain ⟨c,g⟩ := (k.image d).bddAbove
  refine ⟨u,c+1,d,e,fun x r => b x (fun hx => ?_)⟩
  exact (lt_add_one c).not_ge (r.trans (g (mem_image_of_mem u hx)))

theorem tail_normalized (z : Normalized h K v) (t : 0 < a) : Tail h v a :=
  ⟨z.continuous,z.exhausts,fun x r => z.strict x fun hx =>
    t.not_ge (r.trans_eq ((z.zero x).mpr hx))⟩

theorem Tail.cross {h : IsComplexSpace R} (t : Tail h v a) (i : a ≤ b) (j : b ≤ c)
    (l : Coordinates (ThickModel.functions h)) :
    Passage (ThickModel.functions h) (sublevel t.continuous b) (sublevel t.continuous c) := by
  let := h.hausdorff
  exact passage l t.continuous t.exhausts (fun x u => t.strict x (i.trans u.1)) j

variable {r} (t : Tail (example_2_31_i r) v a)
include m t

theorem Tail.finite (i : a ≤ b) (p : 0 < q) :
    let _ := scalars M (sublevel t.continuous b) q
    let _ := topology M (sublevel t.continuous b) q
    FiniteDimensional ℂ (H M (sublevel t.continuous b) q) ∧
      T2Space (H M (sublevel t.continuous b) q) :=
  sublevel_finite m r t.continuous t.exhausts (fun x y => t.strict x (i.trans_eq y.symm)) p

theorem Tail.onto (i : a ≤ b) (j : b ≤ c) (p : 0 < q) :
    Function.Surjective (restriction (example_2_31_i r) M
      (show sublevel t.continuous b ≤ sublevel t.continuous c from
        fun _ u => lt_of_lt_of_le u j) q) :=
  passage_surjective _ m (t.cross i j (coordinates r)) p

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump
