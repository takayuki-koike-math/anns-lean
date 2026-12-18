module

public import Oka.JetInterpolationOrder

/-! Preserving the prescribed finite parts of independent approximate solutions. With isolated obstruction supports, a prior assumption of global solvability is unnecessary. -/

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
variable (hc : (D.map ⊤).comp c = b.scalars)

def Matches (F : Set Y) (n k : F → ℕ) (le : n ≤ k) (Q : ℕ → Prop) : Prop :=
  ∀ j, Q j → ∀ s : (under N).H j, ∀ z : data u j c b M F k,
  (∀ y : F, level u w j c y.val (coordinates D b y.val) (k y) (z y) =
    FormalLifts.restrict u j c y.val a b N (k y) s) →
  ∃ x, Sheaf.H.map (Canonical.mapAb w) j x = s ∧ ∀ y : F,
    FormalLifts.restrict u j c y.val a b M (n y) x =
      lower u M j c y.val (coordinates D b y.val) (le y) (z y)

variable {Q : ℕ → Prop} (i : ∀ j, Q j → locus u w j ⊆ F)
include a b H hf hM hk hN hc d i

theorem fit :
    ∃ r : F → ℕ, n ≤ r ∧ ∀ k ≥ r, ∀ le : n ≤ k, Matches u w c a b F n k le Q := by
  obtain ⟨r,hr,e⟩ := strong u w c a b H hf hM hk hN d
    (fun y => maximal D y.val) (fun y => Locality.maximal_atPoint D y.val)
    (fun y => coordinates D b y.val) (fun y => coordinates_closed D b y.val) n
  obtain ⟨m,hm⟩ := discrete_test u w c a b H hf hM hk hN d hc i
  refine ⟨r ⊔ m,hr.trans le_sup_left,?_⟩
  intro k h le j hj s z hz
  have hs := (hm k (le_sup_right.trans h) j hj s).mpr (fun y => ⟨z y,hz y⟩)
  obtain ⟨x,hx,t⟩ := e k (le_sup_left.trans h) j le s hs z (fun y =>
    (hz y).trans (onFibre_into u N j c y.val _ a (coordinates_closed D b y.val) _ (k y)).symm)
  exact ⟨x,hx,fun y => (onFibre_into u M j c y.val _ a
    (coordinates_closed D b y.val) _ (n y)).symm.trans (t y)⟩

omit d in
theorem fit_finite (h : F.Finite) :
    ∃ r : ℕ, ∀ k ≥ r, ∃ le : n ≤ fun _ => k, Matches u w c a b F n (fun _ => k) le Q := by
  have := h.to_subtype
  obtain ⟨r,hr,e⟩ := fit u w c a b H hf hM hk hN (Leray.isolated_of h.isClosed h.isDiscrete) n hc i
  obtain ⟨m,hm⟩ := Finite.bddAbove_range r
  refine ⟨m,fun k hk => ?_⟩
  have h : r ≤ fun _ => k := fun y => (hm (mem_range_self y)).trans hk
  exact ⟨hr.trans h,e _ h _⟩
end Oka.Grauert.JetInterpolation
