module

public import Oka.JetInterpolationOrder

/-! Finite tests on a closed discrete set cannot detect any obstruction off that set. The test depth may vary without bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts FormalComparison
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
variable {F : Set Y} (d : Remmert.Isolated F)
variable (J : ∀ y : F, Ideal (stalk S y.val)) (hJ : ∀ y, Locality.AtPoint D y.val (J y))
variable (P : ∀ y, Equations S y.val (J y)) (hp : ∀ y, (P y).closedAt D)
variable (n : F → ℕ)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem add_point [T1Space Y] (d : Remmert.Isolated F) (p : Y) :
    Remmert.Isolated (insert p F) := by
  have s := Leray.isolated_of (isClosed_singleton (x := p)) (Set.finite_singleton p).isDiscrete
  intro x
  filter_upwards [s x,d x] with y hy ky h
  rcases h with e|e
  · exact hy e
  · exact ky e

include a b H hk hN d

theorem prescribe_levels (m : Y → ℕ) (v : ∀ y : Y, E u q c y N) :
    ∃ t : (under N).H q, ∀ y ∈ F, FormalLifts.restrict u q c y a b N (m y) t =
      toLevel u N q c y a b (m y) (v y) := by
  obtain ⟨t,ht⟩ := (by_germs u q c a b H hk hN d (fun y => m y.val)
    (fun y => toLevel u N q c y.val a b (m y.val) (v y.val))).mpr (fun y => ⟨_,rfl⟩)
  exact ⟨t,fun y hy => congrFun ht ⟨y,hy⟩⟩

include hf hM

theorem necessary (e : ∀ t : (under N).H q, (∀ y : F,
    LiftsAt u w q c y.val a b t (n y)) → ∃ x, Sheaf.H.map (Canonical.mapAb w) q x = t) :
    locus u w q ⊆ F := by
  intro p hp
  by_contra k
  apply (off_iff u w q c p a b hf hM hk hN).mpr _ hp
  intro v
  apply (point_iff u w q c p a b hf hM hk hN v).mpr
  intro j
  let m (y : Y) := if h : y ∈ F then n ⟨y,h⟩ else j
  let z : ∀ y : Y, E u q c y N := Function.update (fun _ => 0) p v
  obtain ⟨t,ht⟩ := prescribe_levels u q c a b H hk hN (add_point d p) m z
  have sol : ∃ x, Sheaf.H.map (Canonical.mapAb w) q x = t := by
    apply e t
    intro y
    have h := ht y.val (Or.inr y.property)
    have hy : y.val ≠ p := fun he => k (he ▸ y.property)
    rw [show m y.val = n y from dite_eq_left y.property,show z y.val = 0 from
      Function.update_of_ne hy v _,map_zero] at h
    exact ⟨0,(map_zero _).trans h.symm⟩
  have he := ht p (mem_insert _ _)
  rw [show m p = j from dite_eq_right k,show z p = v from Function.update_self _ _ _] at he
  obtain ⟨x,hx⟩ := (global_iff u w q c a b H hf hM hk hN t).mp sol p j
  exact ⟨x,hx.trans he⟩
end Oka.Grauert.JetInterpolation
