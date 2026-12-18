module

public import Oka.FibreFrameConstancy

/-! Simultaneous interpolation of prescribed columns on closed fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank FibreFrame RegularSequence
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
variable {I : Type}
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hM : Coherent R M) (hc : (D.map ⊤).comp c = b.scalars)
variable (hs : IsStein B) (r : Remmert.Isolated E)
variable (t : ∀ y ∈ E, TraceChange.Good u q y d M)

include a b hf hM hs r t in
theorem lift (v : ∀ y : E, I → ↥(TraceBase.H u q c y.val d M)) :
    ∃ x : I → (under M).H q, ∀ y : E, values u q c y.val d x = v y := by
  have h := (FibreInterpolation.onto u q c d a b hs hf hM r).mpr t
  choose x hx using fun i => h (fun y => v y i)
  exact ⟨x,fun y => funext fun i => congrFun (hx i) y⟩

omit [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem of_basis [Fintype I] {x : I → (under M).H q}
    (v : Module.Basis I ℂ ↥(TraceBase.H u q c p d M))
    (h : values u q c p d x = v) : FibreFrame.IsBasis u q c p d x := by
  have e : ⇑(FibreFrame.evaluate u q c p d x) = ⇑(v.equivFun.symm) := by
    funext z
    rw [FibreFrame.evaluate,h,Fintype.linearCombination_apply,Module.Basis.equivFun_symm_apply]
  unfold FibreFrame.IsBasis
  rw [e]
  exact v.equivFun.symm.bijective

include a b hf hM hs r t in
theorem prescribed [Fintype I] (v : ∀ y : E, Module.Basis I ℂ ↥(TraceBase.H u q c y.val d M)) :
    ∃ x : I → (under M).H q, ∀ y : E, values u q c y.val d x = v y ∧
      FibreFrame.IsBasis u q c y.val d x := by
  obtain ⟨x,hx⟩ := lift u q c d a b hf hM hs r t (fun y => v y)
  exact ⟨x,fun y => ⟨hx y,of_basis u q c y.val d (v y) (hx y)⟩⟩
end Oka.Grauert.GlobalFrame
