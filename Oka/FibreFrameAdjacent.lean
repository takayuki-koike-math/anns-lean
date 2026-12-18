module

public import Oka.FibreFrameTest

/-! For a chosen closed fibre basis coming from global classes, the preceding base-change test is exactly the condition that those classes give a local frame. -/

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

include a b hf hM hr k

theorem bijective (s : Spans u q c p d x) :
    Function.Bijective (FlatFamily.beta u M c a b q p) :=
  (FlatFamily.bijective_iff u c d a b hf hM hr p k q).mpr (beta u q c p d a b hf x s)

theorem generate_near (s : Spans u q c p d x) :
    ∃ U : Opens Y, p ∈ U ∧ Stein.Thickening.Generates (Parameter.image u M q)
      (onOpen u q x U) :=
  near u q c p d a b hf (bijective u q c p d a b hf hM hr k x s) hM x s

include hc

theorem adjacent (s : IsBasis u q c p d x) :
    (∃ U : Opens Y, p ∈ U ∧ Frame (onOpen u q x U)) ↔
      ∀ j, q = j+1 → TraceChange.Good u j p d M := by
  obtain ⟨t,j⟩ := (basis_iff u q c p d x).mp s
  have w := bijective u q c p d a b hf hM hr k x t
  rw [frame_iff u q c p d a b hf w hM hc x,
    ← TraceChange.free_iff u q c p d a b hf hM hr k (good u q c p d x t)]
  refine ⟨fun h => ⟨_,h.2⟩,fun ⟨r,h⟩ => ⟨t,?_⟩⟩
  have eq : Fintype.card I = r :=
    j.symm.trans ((basis_dimension u q c p d a b hf w).trans (size_of_near D c _ p b hc h))
  rwa [eq]

theorem zeroth (z : q = 0) (s : IsBasis u q c p d x) :
    ∃ U : Opens Y, p ∈ U ∧ Frame (onOpen u q x U) :=
  (adjacent u q c p d a b hf hM hc hr k x s).mpr (fun _ j => by omega)
end Oka.Grauert.FibreFrame
