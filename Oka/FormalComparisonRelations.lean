module

public import Oka.FormalComparisonDown
public import Oka.FormalComparisonCorrection

/-! Finite-order approximation of relations, uniformly in cohomological degree. Every sufficiently deep relation is induced at the requested order by an actual relation between higher direct image germs. -/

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
variable {I : Ideal (stalk S p)} (P : Equations S p I)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hp : P.closedAt D)

def Induced {n k : ℕ} (le : n ≤ k) : Prop :=
  ∀ y : cohomology u M q c p P k, level u w q c p P k y = 0 →
    ∃ x, pushMap u q c p w x = 0 ∧
      specialize u M q c p P a hp n x = lower u M q c p P le y

include a b hf hM hk hN hp

theorem relations (n : ℕ) :
    ∃ r ≥ n, ∀ k ≥ r, ∀ q, ∀ le : n ≤ k, Induced u w q c p P a hp le := by
  obtain ⟨b₀,hb⟩ := common_correction u w c p a b hk hN I
  obtain ⟨i,hi⟩ := estimates u N c p P a hp b hk hN (b₀+n)
  let j := i+(b₀+n)
  obtain ⟨l,hl⟩ := estimates u M c p P a hp b hf hM j
  have hnj : n ≤ j := by unfold j; omega
  refine ⟨l+j,by omega,fun k hk' q le y hy => ?_⟩
  have hj : j ≤ k := by omega
  have t : lower u M q c p P hj y ∈ (specialize u M q c p P a hp j).range := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [← (hl m (by omega) q).2]
    exact ⟨y,rfl⟩
  obtain ⟨v,hv⟩ := t
  have eq : specialize u N q c p P a hp j (pushMap u q c p w v) = 0 := by
    rw [FormalLifts.natural,hv,← lower_natural,hy,map_zero]
  have he := (hi i le_rfl q).1 (LinearMap.mem_ker.mpr eq)
  obtain ⟨x,hx,hd⟩ := hb b₀ le_rfl q n v he
  refine ⟨x,hx,?_⟩
  have hz := LinearMap.mem_ker.mp (filtration_le u M q c p P a hp n hd)
  rw [map_sub,sub_eq_zero] at hz
  rw [← hz,← lower_specialize u M q c p P a hp hnj,hv,lower_lower]
end Oka.Grauert.FormalComparison
