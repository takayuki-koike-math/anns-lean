module

public import Oka.RegularNakayama
public import Oka.RegularFactor

/-! One regular parameter followed by any tail. Surjectivity for the first and injectivity of the tail suffice to identify the full kernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}

theorem tail_onto (e : Function.Surjective (toCut u q c p M (z :: l))) :
    Function.Surjective (toCut u q c p (fibre u M z) l) := by
  intro y
  obtain ⟨x,rfl⟩ := e y
  exact ⟨_,(toCut_cons u q c p (M := M) z l x).symm⟩

theorem cons_onto (h : Function.Surjective (pushMap u q c p (proj u M z)))
    (t : Function.Surjective (toCut u q c p (fibre u M z) l)) :
    Function.Surjective (toCut u q c p M (z :: l)) := by
  intro y
  obtain ⟨v,hv⟩ := t y
  obtain ⟨w,rfl⟩ := h v
  exact ⟨w,(toCut_cons u q c p (M := M) z l w).trans hv⟩

theorem tail_kernel (e : Function.Injective (Adic.compare u M q c p l))
    (x : E u q c p M) (h : toCut u q c p M l x = 0) :
    x ∈ multiples D c p (Parameter.image u M q) l :=
  (Submodule.Quotient.mk_eq_zero _).mp
    (e (((compare_mk u M q c p l x).trans h).trans (map_zero _).symm))

theorem cons_kernel (hz : FactorIso u M c p z)
    (h : Function.Surjective (pushMap u q c p (proj u M z)))
    (e : Function.Injective (Adic.compare u (fibre u M z) q c p l)) :
    Function.Injective (Adic.compare u M q c p (z :: l)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [compare_mk,toCut_cons] at hx
  obtain ⟨w,hw,he⟩ := preimage_multiples D c p (res u M z q) h
    (tail_kernel u (fibre u M z) q c p e _ hx)
  have k : pushMap u q c p (proj u M z) (v-w) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr he.symm
  obtain ⟨b,hb⟩ := (factor_kernel u M q c p hz _).mp k
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((mem_cons D c p).mpr ⟨b,w,hw,by rw [hb,sub_add_cancel]⟩)
end Oka.Grauert.RegularSequence

