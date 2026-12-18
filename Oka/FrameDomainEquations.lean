module

public import Oka.GlobalFrameBounded
public import Oka.FrameLocus

/-! Analytic equations for the failure of specified global classes to generate or freely generate the stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FrameDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank RegularSequence Stein.Thickening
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
variable (hr : Coherent S (SheafOfModules.unit S))
variable [Fintype I] (x : I → (under M).H q)

abbrev matrix :=
  synthesized c (Parameter.image u M q) p (FibreFrame.atPoint u q c p x)

include a b hf hM

theorem missing_analytic :
    AnalyticSubset B {y | ¬ Function.Surjective (matrix u q c y x)} := by
  have hm := grauert_on_support u a b hf hM q
  apply analytic_iff_equations.mpr
  intro y
  obtain ⟨U,hy,J,fJ,v,hv⟩ := generating hm.1 y
  apply (missing_equations D c b hm (FibreFrame.onOpen u q x U) hv hy).congr
  filter_upwards [U.isOpen.mem_nhds hy] with z hz
  have h : combine c (FibreFrame.onOpen u q x U) hz = matrix u q c z x := by
    unfold matrix
    rw [← FibreFrame.germs_of_open u q c z x hz]
  exact ⟨fun ⟨_,k⟩ => fun e => k (h.symm ▸ e),fun k => ⟨hz,fun e => k (h ▸ e)⟩⟩

include hr in
theorem fails_analytic :
    AnalyticSubset B {y | ¬ Function.Bijective (matrix u q c y x)} := by
  have hm := grauert_on_support u a b hf hM q
  apply analytic_iff_equations.mpr
  intro y
  obtain ⟨U,hy,J,fJ,v,hv⟩ := generating hm.1 y
  apply (fails_equations D c b hr hm (FibreFrame.onOpen u q x U) hv hy).congr
  filter_upwards [U.isOpen.mem_nhds hy] with z hz
  have h : combine c (FibreFrame.onOpen u q x U) hz = matrix u q c z x := by
    unfold matrix
    rw [← FibreFrame.germs_of_open u q c z x hz]
  exact ⟨fun ⟨_,k⟩ => fun e => k (h.symm ▸ e),fun k => ⟨hz,fun e => k (h ▸ e)⟩⟩
end Oka.Grauert.FrameDomain
