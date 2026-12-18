module

public import Oka.FibreFrameNeighbourhood

/-! If restrictions of actual global classes span a closed fibre, they solve the base-change surjectivity test there without needing a Stein base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable [T2Space X] [T2Space Y] (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M)
variable (e : Function.Bijective (FlatFamily.beta u M c a b q p))
variable {I : Type} [Fintype I]

variable (x : I → (under M).H q)

omit [T2Space X] [T2Space Y] in
theorem lift_combination (z : I → ℂ) :
    ∃ w : (under M).H q, FibreInterpolation.closed u q p d M w = evaluate u q c p d x z := by
  let _ := Serre.complexModule ((pull u.σ ⊤).comp c) M q
  refine ⟨∑ i, z i • x i,?_⟩
  rw [← FibreInterpolation.linear_apply u q c p d]
  change FibreInterpolation.linear u q c p d M _ =
    Fintype.linearCombination ℂ (values u q c p d x) z
  rw [map_sum,Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (fun v : ↥(TraceBase.H u q c p d M) => z i • v)
    (FibreInterpolation.linear_apply u q c p d (x i))

omit [T2Space X] [T2Space Y] in
theorem onto (s : Spans u q c p d x) :
    Function.Surjective (FibreInterpolation.closed u q p d M) := by
  intro y
  obtain ⟨z,rfl⟩ := s y
  exact lift_combination u q c p d x z

omit [T2Space X] [T2Space Y] in
theorem good (s : Spans u q c p d x) :
    TraceChange.Good u q p d M := by
  intro y
  obtain ⟨w,rfl⟩ := onto u q c p d x s y
  exact ⟨TraceRestriction.restrict f p M q w,rfl⟩

include hf in
theorem beta (s : Spans u q c p d x) :
    Function.Surjective (FlatFamily.beta u M c a b q p) :=
  (TraceBase.good u q c p d a b hf).mpr (good u q c p d x s)
end Oka.Grauert.FibreFrame
