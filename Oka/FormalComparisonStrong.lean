module

public import Oka.FormalComparisonRelations
public import Oka.FormalLiftsOrders

/-! If an equation is solvable, any prescribed sufficiently deep solution can be matched to the desired order by an exact germ. For a finite-dimensional obstruction stalk the high-order solution alone suffices. -/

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

omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem correct {n k : ℕ} (le : n ≤ k) (h : Induced u w q c p P a hp le)
    (v : E u q c p N) (e : ∃ x, pushMap u q c p w x = v)
    (y : cohomology u M q c p P k)
    (hy : level u w q c p P k y = specialize u N q c p P a hp k v) :
    ∃ x, pushMap u q c p w x = v ∧
      specialize u M q c p P a hp n x = lower u M q c p P le y := by
  obtain ⟨z,rfl⟩ := e
  obtain ⟨x,hx,hx'⟩ := h (y - specialize u M q c p P a hp k z)
    (by rw [map_sub,hy,FormalLifts.natural,sub_self])
  exact ⟨x+z,by rw [map_add,hx,zero_add],
    by rw [map_add,hx',map_sub,lower_specialize,sub_add_cancel]⟩

include a b hf hM hk hN hp

theorem strong (n : ℕ) :
    ∃ r ≥ n, ∀ k ≥ r, ∀ q, ∀ le : n ≤ k, ∀ v : E u q c p N,
    (∃ x, pushMap u q c p w x = v) → ∀ y : cohomology u M q c p P k,
    level u w q c p P k y = specialize u N q c p P a hp k v →
      ∃ x, pushMap u q c p w x = v ∧
        specialize u M q c p P a hp n x = lower u M q c p P le y := by
  obtain ⟨r,hr,j⟩ := relations u w c p P a b hf hM hk hN hp n
  exact ⟨r,hr,fun k hk q le => correct u w q c p P a hp le (j k hk q le)⟩

theorem strong_finite (hi : I ≤ maximal D p)
    (hd : FiniteDimensional ℂ (G c (obstruction u w q) p)) (n : ℕ) :
    ∃ r ≥ n, ∀ k ≥ r, ∀ le : n ≤ k, ∀ v : E u q c p N, ∀ y : cohomology u M q c p P k,
    level u w q c p P k y = specialize u N q c p P a hp k v →
      ∃ x, pushMap u q c p w x = v ∧
        specialize u M q c p P a hp n x = lower u M q c p P le y := by
  obtain ⟨r,hr,e⟩ := strong u w c p P a b hf hM hk hN hp n
  obtain ⟨m,j⟩ := local_order u w q c p P a b hf hM hk hN hi hd
  refine ⟨max m r,by omega,fun k h le v y hy => e k (by omega) q le v ?_ y hy⟩
  apply (j k (by omega) v).mpr
  exact (solves_iff u w q c p P a hp v k).mp ⟨y,hy⟩
end Oka.Grauert.FormalComparison
