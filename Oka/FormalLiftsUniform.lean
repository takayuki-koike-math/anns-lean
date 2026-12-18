module

public import Oka.FormalLiftsFinite

/-! If the obstructions in a set of degrees are concentrated on a finite set, one test order works for every point, degree and right hand side. -/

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

variable {F : Set Y} {Q : ℕ → Prop} (i : ∀ j, Q j → locus u w j ⊆ F)
include a b hf hM hk hN hc i

theorem all_degrees (d : Remmert.Isolated F) :
    ∃ r : ℕ, ∀ n ≥ r, ∀ j, Q j → ∀ v : E u j c p N,
      (∃ x, pushMap u j c p w x = v) ↔
        Solves u w j c p (coordinates D b p) a (coordinates_closed D b p) v n := by
  obtain ⟨V,m,hp,hm⟩ := grauert_support_vanishing u a b hk p
  have e (j : Fin m) : ∃ r : ℕ, ∀ n ≥ r, Q j.val → ∀ v : E u j.val c p N,
      (∃ x, pushMap u j.val c p w x = v) ↔
        Solves u w j.val c p (coordinates D b p) a (coordinates_closed D b p) v n := by
    by_cases h : Q j.val
    · obtain ⟨r,t⟩ := finite_test u w j.val c p a b hf hM hk hN
        (finite_obstruction u w j.val c p a b hf hM hk hN hc (i j.val h) d)
      exact ⟨r,fun n hn _ => t n hn⟩
    exact ⟨0,fun _ _ t => (h t).elim⟩
  obtain ⟨r,hr⟩ := Exceptional.uniform (P := fun j : Fin m => fun n =>
    Q j.val → ∀ v : E u j.val c p N, (∃ x, pushMap u j.val c p w x = v) ↔
      Solves u w j.val c p (coordinates D b p) a (coordinates_closed D b p) v n) e
  refine ⟨r,fun n hn j hj v => ?_⟩
  by_cases k : j < m
  · exact hr n hn ⟨j,k⟩ hj v
  have ht : p ∉ moduleSupport (Parameter.image u N j) :=
    fun t => t ⟨V,hp,hm Subset.rfl hN j (le_of_not_gt k)⟩
  have h : pushMap u j c p w 0 = v := (map_zero _).trans (germ_zero c ht v).symm
  exact ⟨fun _ => solves_of_eq u w j c p _ a _ h n,fun _ => ⟨0,h⟩⟩

include H in
theorem uniform (he : F.Finite) :
    ∃ r : ℕ, ∀ n ≥ r, ∀ j, Q j → ∀ v : (under N).H j,
      (∃ x, Sheaf.H.map (Canonical.mapAb w) j x = v) ↔
        ∀ y : F, LiftsAt u w j c y.val a b v n := by
  have := he.to_subtype
  obtain ⟨r,hr⟩ := Exceptional.uniform (I := F) (P := fun y n =>
    ∀ j, Q j → ∀ v : E u j c y.val N, (∃ x, pushMap u j c y.val w x = v) ↔
      Solves u w j c y.val (coordinates D b y.val) a (coordinates_closed D b y.val) v n)
    (fun y => all_degrees u w c y.val a b hf hM hk hN hc i
      (Leray.isolated_of he.isClosed he.isDiscrete))
  refine ⟨r,fun n hn j hj v => ⟨fun e y =>
    (global_iff u w j c a b H hf hM hk hN v).mp e y.val n,fun e => ?_⟩⟩
  apply (global_germs u w j c a b H hf hM hk hN v).mpr
  intro y
  by_cases h : y ∈ F
  · exact (hr n hn ⟨y,h⟩ j hj _).mpr (e ⟨y,h⟩)
  exact off u w j c y (fun t => h (i j hj t)) _
end Oka.Grauert.FormalLifts
