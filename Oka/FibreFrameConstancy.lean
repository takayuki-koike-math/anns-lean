module

public import Oka.FibreFramePersistence

/-! Persistence of actual bases versus freeness of the direct image in top degree. The former uses fibre dimensions, the latter uses all jet lengths. -/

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
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hM : Coherent R M) (hc : (D.map ⊤).comp c = b.scalars)
variable (hr : Coherent S (SheafOfModules.unit S)) (k : RegularSequence.FlatAlong u M p d)
variable (x : I → (under M).H q)

open CohomologicalDimension

include a b hf hM hc

theorem constant_test (s : IsBasis u q c p d x)
    (t : ∀ᶠ y in 𝓝 p, Function.Bijective (FlatFamily.beta u M c a b q y)) :
    (∀ᶠ y in 𝓝 p, IsBasis u q c y d x) ↔
      ∀ᶠ y in 𝓝 p, ClosedFibre.h u M c d q y = ClosedFibre.h u M c d q p := by
  obtain ⟨sp,r⟩ := (basis_iff u q c p d x).mp s
  refine ⟨fun h => h.mono fun y hy => ((basis_iff u q c y d x).mp hy).2.trans r.symm,fun h => ?_⟩
  filter_upwards [spans_near u q c p d a b hf t.self_of_nhds hM hc x sp t,h] with y i j
  exact (basis_iff u q c y d x).mpr ⟨i,j.trans r⟩

theorem top_basis (s : IsBasis u q c p d x)
    (t : ∀ᶠ y in 𝓝 p, relative M y a hf ≤ q) :
    (∀ᶠ y in 𝓝 p, IsBasis u q c y d x) ↔
      ∀ᶠ y in 𝓝 p, ClosedFibre.h u M c d q y = ClosedFibre.h u M c d q p :=
  constant_test u q c p d a b hf hM hc x s (t.mono fun y ty =>
    TopFibre.bijective u q c y a b hf hM ((relative_le u M q y a b hf).mp ty))

theorem top_frame (s : IsBasis u q c p d x) (le : relative M p a hf ≤ q) :
    (∃ U : Opens Y, p ∈ U ∧ Frame (onOpen u q x U)) ↔
      ∀ n, TopFibre.length u q c p d M n =
        ClosedFibre.h u M c d q p * LocalRank.ringLength D c p n := by
  obtain ⟨sp,r⟩ := (basis_iff u q c p d x).mp s
  have e := TopFibre.bijective u q c p a b hf hM ((relative_le u M q p a b hf).mp le)
  rw [← TopFibre.every_order u q c p d a b hf hM hc le,r,frame_iff u q c p d a b hf e hM hc x]
  exact and_iff_right sp
end Oka.Grauert.FibreFrame
