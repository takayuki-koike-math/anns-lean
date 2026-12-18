module

public import Oka.FormalFrameEvaluation

/-! The jets of the chosen global classes are a genuine module basis, with a unique series expansion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing CompletedAction
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable {M : SheafOfModules.{0} R} {n m : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable {I : Type} [Fintype I] (x : I → (under M).H q)
variable (h : Function.Bijective (FrameDomain.matrix u q c p x))
variable (hp : p ∈ V) (s : GlobalFrame.Stable u q c d x V)

abbrev generators : I → threads u q p d M l :=
  fun i => into u q p d M l (TraceFrame.columns u q p x i)

def basis :
    let _ := onThreads u q p d l M
    Module.Basis I (baseRing D p P) ↥(threads u q p d M l) :=
  let _ := onThreads u q p d l M
  Module.Basis.ofEquivFun (equiv u q c p d l a b hf hM x h).symm

theorem basis_apply (i : I) :
    basis u q c p d l a b hf hM x h i = generators u q p d l x i := by
  let _ := onThreads u q p d l M
  rw [basis,Module.Basis.coe_ofEquivFun]
  exact unit u q c p d l a b hf hM x h i

theorem combination (z : I → baseRing D p P) :
    let _ := onThreads u q p d l M
    equiv u q c p d l a b hf hM x h z =
      ∑ i, z i • generators u q p d l x i := by
  let _ := onThreads u q p d l M
  have e : z = ∑ i, z i • Pi.single i (1 : baseRing D p P) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,apply_ite]
  dsimp only
  conv => lhs; rw [e]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    ((equiv u q c p d l a b hf hM x h).map_smul (z i) _).trans
      (congrArg (z i • ·) (unit u q c p d l a b hf hM x h i))

include c a b hf hM h in
theorem expansion (w : threads u q p d M l) :
    let _ := onThreads u q p d l M
    ∃! z : I → baseRing D p P, (∑ i, z i • generators u q p d l x i) = w := by
  let _ := onThreads u q p d l M
  let e := equiv u q c p d l a b hf hM x h
  have he := combination u q c p d l a b hf hM x h
  exact ⟨e.symm w,(he _).symm.trans (e.apply_symm_apply w),
    fun z hz => e.injective (((he z).trans hz).trans (e.apply_symm_apply w).symm)⟩
end Oka.Grauert.FormalFrame
