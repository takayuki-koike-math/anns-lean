module

public import Oka.TraceRadicalRestriction

/-! An equivalence canonical on the unchanged classes, even if the ideals agree only up to radical near p. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceRadical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceContinuity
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
variable {Z : Ideals S} (k : Local Z) (j : Refines D p P Q)

variable (e : ∀ᶠ y in 𝓝 p, y ∈ zeros P ↔ y ∈ zeros Q)

theorem roundtrip (k : Refines D p Q P) (x : threads u q p d M l) :
    restrict u q c p d a b hf hM t l k (restrict u q c p d a b hf hM l t j x) = x :=
  DFunLike.congr_fun ((trans u q c p d a b hf hM l t l j k).trans
    (identity u q c p d a b hf hM l (j.trans p k))) x

def equiv :
    threads u q p d M l ≃ₗ[StalkRing.stalk S p] threads u q p d M t where
  toLinearMap := restrict u q c p d a b hf hM l t ((both p D b l t).mpr e).1
  invFun := restrict u q c p d a b hf hM t l ((both p D b l t).mpr e).2
  left_inv := roundtrip u q c p d a b hf hM l t ((both p D b l t).mpr e).1 ((both p D b l t).mpr e).2
  right_inv := roundtrip u q c p d a b hf hM t l ((both p D b l t).mpr e).2 ((both p D b l t).mpr e).1

theorem equiv_into (x : H u.σ p M q) :
    equiv u q c p d a b hf hM l t e (into u q p d M l x) = into u q p d M t x :=
  restrict_into u q c p d a b hf hM l t ((both p D b l t).mpr e).1 x

theorem equiv_unique (w : threads u q p d M l ≃ₗ[StalkRing.stalk S p] threads u q p d M t)
    (h : ∀ x, w (into u q p d M l x) = into u q p d M t x) :
    w = equiv u q c p d a b hf hM l t e := by
  apply LinearEquiv.ext
  intro x
  exact DFunLike.congr_fun (unique u q c p d a b hf hM l t ((both p D b l t).mpr e).1
    w.toLinearMap (equiv u q c p d a b hf hM l t e).toLinearMap
    (fun v => (h v).trans (equiv_into u q c p d a b hf hM l t e v).symm)) x
end Oka.Grauert.TraceRadical
