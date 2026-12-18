module

public import Oka.AnalyticPullbackExtension

/-! Reduction modulo the second maximal ideal and generation of the closed fibre by the original total space. -/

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

scoped instance commAt : CommRing (ringAt u v a c p) :=
  { (inferInstance : Ring (stalk (sheaf u v a c) p)) with
    mul_comm := by
      intro s t
      obtain ⟨U,h,d,e,rfl,rfl⟩ := StalkRing.pair s t
      rw [← map_mul,← map_mul]
      exact congrArg (germ _ h)
        (ClosedQuotient.comm (unthick (product a c)) (ideal u v a c) d e) }

abbrev oldIdeal := (ProductGerm.maximalAt B (f p.val.1)).map (onStalk u p.val.1)

abbrev newIdeal := (ProductGerm.maximalAt C p.val.2).map (fromSecond u v a c b p)

theorem closed_onto (s : ringAt u v a c p) :
    ∃ t, fromFirst u v a c b p t - s ∈ newIdeal u v a c b p := by
  obtain ⟨w,rfl⟩ := quotient_surjective u v a c b p s
  let Q := quotient u v a c b p
  have e : Q.comp (ProductGerm.snd a c p.val.1 p.val.2) =
      fromSecond u v a c b p :=
    RingHom.ext (fun t => (fromSecond_eq u v a c b p t).symm)
  have h : (ProductGerm.over a c p.val.1 p.val.2).map Q = newIdeal u v a c b p := by
    rw [ProductGerm.over,Ideal.map_map,e]
  refine ⟨ProductGerm.atRight a c p.val.1 p.val.2 w,?_⟩
  rw [fromFirst_eq,← h,← map_sub]
  apply Ideal.mem_map_of_mem
  simpa only [neg_sub] using (ProductGerm.over a c p.val.1 p.val.2).neg_mem
    (ProductGerm.slice_difference a c w)

theorem compatible_scalar (z : ℂ) :
    fromFirst u v a c b p (scalar a p.val.1 z) =
      fromSecond u v a c b p (scalar c p.val.2 z) :=
  scalar_eq u v a c b p (compatible u v a c b p) z
end Oka.Grauert.AnalyticPullback
