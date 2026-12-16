module

public import Oka.AdicDerivedMaps

/-! A finite comparison estimate, simultaneous in the cohomological degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable {l m r : List (Coeff S ⊤)}
variable {z w t : Coeff S ⊤}
variable (M) (c : ℂ →+* Coeff S ⊤) (p : Y)


/-- The deeper ideal must control both the kernel of the deep comparison
and the image of transition to the shallower level. -/
structure Estimate (l m : List (Coeff S ⊤)) : Prop where
  refines : Refines l m
  kernel : ∀ q (x : E u q c p M), toCut u q c p M l x = 0 →
    x ∈ multiples D c p (Parameter.image u M q) m
  lift : ∀ q, (step u q c p M refines).range ≤ (toCut u q c p M m).range

section
variable {u M c p}

theorem Estimate.deeper (e : Estimate u M c p l m) (h : Refines r l) :
    Estimate u M c p r m where
  refines := h.trans e.refines
  kernel q x hx := e.kernel q x (by rw [← step_toCut u q c p h x,hx,map_zero])
  lift q := by
    rintro _ ⟨x,rfl⟩
    rw [← step_comp u q c p h e.refines]
    exact e.lift q ⟨_,rfl⟩

theorem Estimate.shallower (e : Estimate u M c p l m) (h : Refines m r) :
    Estimate u M c p l r where
  refines := e.refines.trans h
  kernel q x hx := multiples_le D c p _ h (e.kernel q x hx)
  lift q := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := e.lift q ⟨x,rfl⟩
    exact ⟨y,by rw [← step_comp u q c p e.refines h,← hy,step_toCut]⟩

end

theorem empty : Estimate u M c p [] [] where
  refines := Refines.refl _
  kernel q x hx := by
    change pushMap u q c p (𝟙 M) x = 0 at hx
    rw [push_id] at hx
    exact hx.symm ▸ Submodule.zero_mem _
  lift q := by
    rintro _ ⟨x,rfl⟩
    rw [step_id]
    exact ⟨x,push_id u q c p x⟩

theorem all_multiples (l : List (Coeff S ⊤)) (q : ℕ) :
    multiples D c p (Parameter.image u M q) l ≤ (toCut u q c p M l).ker := by
  have e (m : List (Coeff S ⊤)) (h : ∀ s ∈ m, s ∈ l) :
      multiples D c p (Parameter.image u M q) m ≤ (toCut u q c p M l).ker := by
    induction m with
    | nil => exact bot_le
    | cons z m ih =>
      rw [multiples]
      refine sup_le ?_ (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))
      rintro _ ⟨x,rfl⟩
      rw [LinearMap.mem_ker,scale,← derived_times]
      exact push_zero u q c p (annihilate u M (Refines.refl l) (h z List.mem_cons_self)) x
  exact e l (fun _ h => h)

end Oka.Grauert.Adic
