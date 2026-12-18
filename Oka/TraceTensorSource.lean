module

public import Oka.TraceTensorFinite
public import Oka.SquareTensorTrace

/-! The tensor criterion directly for the actual stalk of the right derived direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase StalkModule RegularSequence IdealFamily Stein.Open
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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}
variable (k : FlatAlong u M p d) (h : TraceChange.Good u q p d M)
variable {K : ModuleCat.{0} (StalkRing.stalk S p)} {W' : AbSheaf (Fiber f p)}
variable (v' : K → (trace f p M ⟶ W'))
open TraceFormal TraceTower
open scoped TensorProduct

include a b hf hM hr k h

theorem on_source (j : IsFiniteLength (StalkRing.stalk S p) K) (t : Represents u p d v') :
    let _ := StalkRing.ring D p
    let _ := structureAt c (im u.σ M q) p
    ∃ e : (K ⊗[StalkRing.stalk S p] source u.σ c p M q) ≃+ W'.H q,
      ∀ y z, e (y ⊗ₜ[StalkRing.stalk S p] z) =
        Sheaf.H.map (v' y) q (SupportTrace.equiv u.σ c p M hf q z) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c (im u.σ M q) p
  obtain ⟨e,he⟩ := finite_length u q c p d a b hf hM hr k h v' j t
  let i := (BaseSquare.toTrace u.σ c p M hf q).lTensor K
  exact ⟨i.toAddEquiv.trans e,fun y z => he y (BaseSquare.toTrace u.σ c p M hf q z)⟩
end Oka.Grauert.TraceTensor
