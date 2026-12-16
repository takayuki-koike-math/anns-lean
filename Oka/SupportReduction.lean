module

public import Oka.SupportEquations
public import Oka.ThickGrauert

/-! Passing to the reduction preserves the entire support. This nilpotent form of Nakayama does not require finite generation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {U V W : Opens X} {p : X}
variable {A : Functions X} (T : Thickening R A)



theorem ZeroOn.annihilate (h : ZeroOn (T.graded M) U)
    (i : V ≤ U) {n : ℕ} {a : Coeff R V} (ha : Kills T.π n a) (s : Sec M V) :
    a • s = 0 := by
  induction n generalizing V with
  | zero => change a = 0 at ha; rw [ha,zero_smul]
  | succ n ih =>
    let t : Sec (T.part M) V := ⟨s,T.reduce_zero s (h i (T.q M V s))⟩
    have e := T.ann_part (M := M) (a := a)
      (fun W j b hb w => ih (j.trans i) (ha W j b hb) w) t
    exact congrArg (fun z : Sec (T.part M) V => z.val) e

theorem zeroOn_reduction : ZeroOn (T.graded M) U ↔ ZeroOn M U := by
  refine ⟨?_,fun h => ZeroOn.graded T h⟩
  intro h V i s
  choose W hw n hn using T.nil
  apply local_eq M (A := fun p => W p ⊓ V) (fun _ => inf_le_right)
    (fun p hp => ⟨p,hw p,hp⟩)
  intro p
  have e := T.kills_res (hn p) (inf_le_left (b := V))
  rw [map_one] at e
  rw [rst_zero]
  simpa only [one_smul] using ZeroOn.annihilate T h (inf_le_right.trans i)
    e (rst M inf_le_right s)

theorem support_reduction (M : SheafOfModules.{0} R) :
    moduleSupport (T.graded M) = moduleSupport M := by
  ext x
  simp only [moduleSupport,mem_ofPred_eq,zeroOn_reduction T]

include T in
theorem support_analytic_thickening (a : Atlas A) (h : Coherent R M) :
    AnalyticSubset A (moduleSupport M) := by
  rw [← support_reduction T M]
  exact support_analytic a (T.graded_coherent h)

end Oka.Grauert
