module

public import Oka.TraceContinuityLevel

/-! Linear maps of limits are uniquely determined by actual classes under a cofinality condition at one stalk. -/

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

def Refines (D : Thickening S B) (p : Y) (P Q : Ideals S) : Prop :=
  ∀ n, ∃ m, power D P m p ≤ power D Q n p

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem of_le (D : Thickening S B) (e : P p ≤ Q p) : Refines D p P Q := by
  let _ := StalkRing.ring D p
  exact fun n => ⟨n,Ideal.pow_right_mono e n⟩

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem Refines.trans {Z : Ideals S} (e : Refines D p P Q) (j : Refines D p Q Z) :
    Refines D p P Z := by
  intro n
  obtain ⟨r,hr⟩ := j n
  obtain ⟨s,hs⟩ := e r
  exact ⟨s,hs.trans hr⟩

include c a b hf hM in
theorem unique (j : Refines D p P Q)
    (v w : threads u q p d M l →ₗ[StalkRing.stalk S p] threads u r p d N t)
    (e : ∀ x, v (into u q p d M l x) = w (into u q p d M l x)) :
    v = w := by
  apply LinearMap.ext
  intro y
  apply TraceTower.ext u r p d N t
  intro n
  obtain ⟨m,hm⟩ := j n
  have h : power D P m p ≤ Module.annihilator (StalkRing.stalk S p) (level u r p d Q N n) :=
    hm.trans (annihilator u r p d t N n)
  exact DFunLike.congr_fun (determined u q c p d a b hf hM l m h
    ((ev u r p d N t n).comp v) ((ev u r p d N t n).comp w)
    (fun x => congrArg (ev u r p d N t n) (e x))) y
end Oka.Grauert.TraceContinuity
