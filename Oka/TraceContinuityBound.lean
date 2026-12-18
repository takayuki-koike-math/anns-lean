module

public import Oka.TraceContinuityFinite

/-! One threshold works for all degrees, all target coefficients and all stalk-linear maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceContinuity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower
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
variable {P Q : Ideals S} (l : Local P)
variable (hn : ProperSupport f N) (hN : Coherent R N)
variable {F : SheafOfModules.{0} R} (hk : ProperSupport f F) (hF : Coherent R F)
variable {r s : ℕ}
variable (t : Local Q)

include c a b hf hM
theorem controls (j : Refines D p P Q) (n : ℕ) :
    ∃ m : ℕ, ∀ (q r : ℕ) (N : SheafOfModules.{0} R)
      (v : threads u q p d M l →ₗ[StalkRing.stalk S p] threads u r p d N t) (x y),
        ev u q p d M l m x = ev u q p d M l m y →
          ev u r p d N t n (v x) = ev u r p d N t n (v y) := by
  obtain ⟨i,hi⟩ := j n
  obtain ⟨m,r,e⟩ := TraceStability.estimates u c p d a b hf hM l i
  refine ⟨m,?_⟩
  intro q s N v x y h
  have a := kernel_le u q c p d a b hf hM l i m r (e m le_rfl q).1
    (hi.trans (annihilator u s p d t N n)) ((ev u s p d N t n).comp v)
  have b := a (show x-y ∈ LinearMap.ker (ev u q p d M l m) from
    LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self]))
  rwa [LinearMap.mem_ker,LinearMap.comp_apply,map_sub,map_sub,sub_eq_zero] at b
end Oka.Grauert.TraceContinuity
