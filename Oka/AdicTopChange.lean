module

public import Oka.AdicTopDegree

/-! In the top degree every quotient commutes with the direct image. The ideal may have any finite set of generators. -/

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

variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y) {Z : Set X}


variable (ht : Upper u q p Z) (hZ : moduleSupport M ⊆ Z) (hM : Coherent R M)
include ht hZ hM

theorem top_kernel (l : List (Coeff S ⊤)) :
    (toCut u q c p M l).ker ≤ multiples D c p (Parameter.image u M q) l := by
  induction l generalizing M with
  | nil =>
    intro x hx
    change pushMap u q c p (𝟙 M) x = 0 at hx
    rw [push_id] at hx
    exact hx.symm ▸ Submodule.zero_mem _
  | cons z l ih =>
    intro x hx
    rw [LinearMap.mem_ker,toCut_cons] at hx
    let a := ((direct u.σ).rightDerived q).map (proj u M z)
    have e : (morph c p (𝟙 (Parameter.image u (fibre u M z) q))).range ≤ (morph c p a).range := by
      rw [LinearMap.range_eq_top.mpr (top_surjective u q c p ht (proj u M z)
        hZ hM (fibre_coherent u M z hM))]
      exact le_top
    have h := ih ((fibre_support u M z).trans hZ) (fibre_coherent u M z hM) hx
    obtain ⟨b,hb,he⟩ := lift_multiples D c p _ _ e h
    rw [ComplexStalk.id] at he
    change pushMap u q c p (proj u M z) b = pushMap u q c p (proj u M z) x at he
    obtain ⟨y,hy⟩ := top_principal u q c p ht hZ hM z (x-b) (by rw [map_sub,he,sub_self])
    exact (mem_cons D c p).mpr ⟨y,b,hb,by rw [hy,sub_add_cancel]⟩

theorem top_compare (l : List (Coeff S ⊤)) : Function.Bijective (compare u M q c p l) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (top_kernel u q c p ht hZ hM l hx)
  · intro y
    obtain ⟨x,rfl⟩ := top_lift u q c p ht hZ hM l y
    exact ⟨Submodule.Quotient.mk x,rfl⟩
end Oka.Grauert.Adic
