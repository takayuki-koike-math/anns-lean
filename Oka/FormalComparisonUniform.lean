module

public import Oka.FormalComparisonDefectImage
public import Oka.FormalLiftsUniform

/-! A common lower and upper order for computing the obstruction stalks in any specified set of degrees with a finite common support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hc : (D.map ⊤).comp c = b.scalars)

variable {F : Set Y} {Q : ℕ → Prop} (i : ∀ j, Q j → locus u w j ⊆ F)
include a b hf hM hk hN hc i

theorem lower_order (d : Remmert.Isolated F) :
    ∃ r : ℕ, ∀ n ≥ r, ∀ j, Q j →
      (pointClass u w j c p a b n).ker = (FormalLifts.projection u w j c p).ker := by
  obtain ⟨r,e⟩ := FormalLifts.all_degrees u w c p a b hf hM hk hN hc i d
  refine ⟨r,fun n hn j hj => ?_⟩
  rw [count_ker]
  exact Submodule.ext fun v => (e n hn j hj v).symm.trans
    (ComplexStalk.exact c p (ShortComplex.exact_cokernel (derivedMap u w j)) v).symm

theorem uniform (he : F.Finite) :
    ∃ r : ℕ, ∀ n ≥ r, ∃ l : ℕ, ∀ k ≥ l, ∀ j, Q j → ∀ y : F,
      computes u w j c y.val a b k n := by
  have := he.to_subtype
  obtain ⟨r,hr⟩ := Exceptional.uniform (I := F) (P := fun y n =>
    ∀ j, Q j → (pointClass u w j c y.val a b n).ker = (FormalLifts.projection u w j c y.val).ker)
    (fun y => lower_order u w c y.val a b hf hM hk hN hc i
      (Leray.isolated_of he.isClosed he.isDiscrete))
  refine ⟨r,fun n hn => ?_⟩
  obtain ⟨l,t⟩ := Exceptional.uniform (I := F) (P := fun y k => ∀ j,
    (pointArrow u w j c y.val b k n).range = (pointClass u w j c y.val a b n).range)
    (fun y => stable u w c y.val _ a b hk hN (coordinates_closed D b y.val) n)
  exact ⟨l,fun k h j hj y => ⟨hr n hn y j hj,t k h y j⟩⟩
end Oka.Grauert.FormalComparison
