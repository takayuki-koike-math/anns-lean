module

public import Oka.FormalLiftsOrders

/-! Global lifting of sections from a finite number of ordinary congruences. The sheaves may have nilpotents and the chosen ideals can change with the point. -/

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

variable {F : Set Y} (i : locus u w 0 ⊆ F) (he : F.Finite)
variable (J : ∀ y : Y, Ideal (stalk S y)) (L : ∀ y, Equations S y (J y))
variable (hi : ∀ y, J y ≤ maximal D y)

include c a b H hf hM hk hN hc i he hi

theorem section_orders :
    ∃ r : ℕ, ∀ n ≥ r, ∀ s : Sec N ⊤,
      (∃ t, action w ⊤ t = s) ↔ ∀ y : F, LocalCongruence u w y.val (L y.val) s n := by
  have := he.to_subtype
  obtain ⟨r,hr⟩ := Exceptional.uniform (I := F) (P := fun y n =>
    ∀ v : E u 0 c y.val N, (∃ x, pushMap u 0 c y.val w x = v) ↔
      LocalTest u w 0 c y.val (L y.val) v n) (fun y =>
    local_order u w 0 c y.val (L y.val) a b hf hM hk hN (hi y.val)
      (finite_obstruction u w 0 c y.val a b hf hM hk hN hc i
        (Leray.isolated_of he.isClosed he.isDiscrete)))
  refine ⟨r,fun n hn s => ⟨?_,?_⟩⟩
  · rintro ⟨t,rfl⟩ y
    exact reduce_section u w y.val (L y.val) t n
  intro e
  apply (by_neighbourhoods u w a b H hf hM hk hN s).mpr
  intro y
  apply recover u w c y (L y) s
  by_cases h : y ∈ F
  · apply (hr n hn ⟨y,h⟩ _).mpr
    unfold LocalTest transported
    rw [LinearEquiv.apply_symm_apply]
    exact (congruence_iff (openLift u (L y).U) (cut (f := f) w (L y).U) (subScalars (L y).U c)
      (L y).x (L y).list (piece (f := f) (L y).U N s) n).mp (e ⟨y,h⟩)
  exact off u w 0 c y (fun t => h (i t)) _

omit hi in
theorem sections_order :
    ∃ r : ℕ, ∀ n ≥ r, ∀ s : Sec N ⊤,
      (∃ t, action w ⊤ t = s) ↔ ∀ y : F,
        ∃ v : Sec (truncation u M y.val (coordinates D b y.val) n) ⊤,
          action (term u w y.val (coordinates D b y.val) n) ⊤ v =
          action (out (openLift u (coordinates D b y.val).U) _
            (mixed (coordinates D b y.val).list n)) ⊤
            (piece (f := f) (coordinates D b y.val).U N s) := by
  obtain ⟨r,e⟩ := section_orders u w c a b H hf hM hk hN hc i he (maximal D)
    (coordinates D b) (fun _ => le_rfl)
  exact ⟨r,fun n hn s => ⟨fun h y =>
    (infinitesimal u w c a b H hf hM hk hN s).mp h y.val n,fun h =>
    (e n hn s).mpr (fun y => around_global _ _ _ (h y))⟩⟩
end Oka.Grauert.FormalLifts
