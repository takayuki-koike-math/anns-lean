module

public import Oka.FormalLiftsFinite

/-! In top degree the dimension of the obstruction stalk bounds the required order. The global codimension works simultaneously at all points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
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

include a b hf hM hk hN

theorem top_test (hd : FiniteDimensional ℂ (G c (obstruction u w q) p))
    (h : CohomologicalDimension.relative M p a hf ≤ q)
    (k : CohomologicalDimension.relative N p a hk ≤ q)
    {n : ℕ} (hn : size u w q c p ≤ n) (v : E u q c p N) :
    (∃ x, pushMap u q c p w x = v) ↔
      Solves u w q c p (coordinates D b p) a (coordinates_closed D b p) v n := by
  refine ⟨fun ⟨x,e⟩ => solves_of_eq u w q c p _ a _ e n,?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := top_lift u M q c p _ a b hf (coordinates_closed D b p) le_rfl
    ((CohomologicalDimension.relative_le u M q p a b hf).mp h) hM n y
  apply sufficient u w q c p a b hf hM hk hN hd hn v (x := x)
  change v - pushMap u q c p w x ∈ filtration u N q c p (maximal D p) n
  rw [← LocalAdic.top_kernel u N q c p _ a b hk (coordinates_closed D b p) le_rfl
    ((CohomologicalDimension.relative_le u N q p a b hk).mp k) hN n, LinearMap.mem_ker,
    map_sub,natural,hy,sub_self]

variable {F : Set Y} (i : locus u w q ⊆ F) (he : F.Finite)
include H hc i he

theorem size_le (y : F) :
    size u w q c y.val ≤ Module.finrank ℂ (quotientSpace u w q c) := by
  let _ := he.fintype
  rw [codimension u w q c a b H hf hM hk hN hc i he]
  exact Finset.single_le_sum (f := fun t : F => size u w q c t.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)

theorem top_global
    (h : ∀ y : F, CohomologicalDimension.relative M y.val a hf ≤ q)
    (k : ∀ y : F, CohomologicalDimension.relative N y.val a hk ≤ q)
    {n : ℕ} (hn : Module.finrank ℂ (quotientSpace u w q c) ≤ n) (v : (under N).H q) :
    (∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v) ↔
      ∀ y : F, LiftsAt u w q c y.val a b v n := by
  refine ⟨fun e y => (global_iff u w q c a b H hf hM hk hN v).mp e y.val n,fun e => ?_⟩
  apply (global_germs u w q c a b H hf hM hk hN v).mpr
  intro y
  by_cases j : y ∈ F
  · let z : F := ⟨y,j⟩
    exact (top_test u w q c y a b hf hM hk hN
      (finite_obstruction u w q c y a b hf hM hk hN hc i
        (Leray.isolated_of he.isClosed he.isDiscrete))
      (h z) (k z) ((size_le u w q c a b H hf hM hk hN hc i he z).trans hn) _).mpr (e z)
  exact off u w q c y (fun t => j (i t)) _
end Oka.Grauert.FormalLifts
