module

public import ANNSUeda.HolonomyGauge

/-! # ANNS IV.8.13. The order of a flat line is the cardinality of its holonomy image. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open Ueda.Flat
namespace Monodromy

variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)
  (hV : ∀ j, IsOpen (V j)) (hc : ∀ x, ∃ j, x ∈ V j) (t : Flat.Cocycle V)

theorem finite_range {G : Type} [Group G] (f : G →* Circle)
    {n : ℕ} (hn : 0 < n) (h : ∀ g,f g ^ n = 1) : Finite f.range := by
  have hr := Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hn (1 : ℂ))
  refine Set.finite_coe_iff.mpr (Set.Finite.of_finite_image (f := ((↑) : Circle → ℂ))
    (hr.subset ?_) Circle.coe_injective.injOn)
  rintro _ ⟨y,⟨g,rfl⟩,rfl⟩
  have he := congrArg ((↑) : Circle → ℂ) (h g)
  simpa [Polynomial.IsRoot,sub_eq_zero] using he

theorem card_dvd {G : Type} [Group G] (f : G →* Circle)
    [Finite f.range] {n : ℕ} (h : ∀ g,f g ^ n = 1) : Nat.card f.range ∣ n := by
  let _ : IsCyclic f.range :=
    isCyclic_of_injective_ringHom (Circle.coeHom.comp f.range.subtype)
      (Circle.coe_injective.comp Subtype.val_injective)
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := f.range)
  rw [← hg]
  apply orderOf_dvd_of_pow_eq_one
  apply Subtype.ext
  obtain ⟨a,ha⟩ := g.property
  change (g.val : Circle) ^ n = 1
  exact ha ▸ h a

theorem exponent_iff [PathConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (x : Z) (n : ℕ) :
    Flat.classOf V t ^ n = 1 ↔ ∀ γ,t.holonomy V hV hc x γ ^ n = 1 := by
  rw [← map_pow]
  simp_rw [← power V hV hc t n x]
  exact ⟨fun he => trivial_holonomy V hV hc _ he x,trivial V hV hc _ x⟩

theorem finite_iff [PathConnectedSpace Z] [LocallyPathConnectedSpace Z] (x : Z) :
    IsOfFinOrder (Flat.classOf V t) ↔ Finite (t.holonomy V hV hc x).range := by
  rw [isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨n,hn,h⟩
    exact finite_range _ hn ((exponent_iff V hV hc t x n).mp h)
  intro hf
  let f := t.holonomy V hV hc x
  refine ⟨Nat.card f.range,Nat.card_pos,(exponent_iff V hV hc t x _).mpr ?_⟩
  intro g
  exact congrArg f.range.subtype (pow_card_eq_one' (x := f.rangeRestrict g))

theorem order [PathConnectedSpace Z] [LocallyPathConnectedSpace Z] (x : Z) :
    orderOf (Flat.classOf V t) = Nat.card (t.holonomy V hV hc x).range := by
  let f := t.holonomy V hV hc x
  by_cases hf : Finite f.range
  · apply Nat.dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      exact (exponent_iff V hV hc t x _).mpr fun g =>
        congrArg f.range.subtype (pow_card_eq_one' (x := f.rangeRestrict g))
    exact card_dvd f ((exponent_iff V hV hc t x _).mp (pow_orderOf_eq_one _))
  let _ : Infinite f.range := not_finite_iff_infinite.mp hf
  rw [Nat.card_eq_zero_of_infinite]
  exact Nat.eq_zero_of_not_pos (fun h =>
    hf ((finite_iff V hV hc t x).mp (orderOf_pos_iff.mp h)))

end Monodromy

end
end ANNS.ChapterIV.SmoothCurve
