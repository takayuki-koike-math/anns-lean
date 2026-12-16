module

public import Oka.AdicHead

/-! Adding a generator preserves the comparison estimate, with intermediate powers for the two obstructions. -/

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
variable {v y : Coeff S ⊤}


/-- First move into the image for the new generator and then apply its
kernel estimate. This allows the other generators to have independently
chosen exponents. -/
theorem lift_kernel {e : z = t*w} (h : Lifts u M c p e) (hd : Detects u M c p w y)
    (q : ℕ) (x : E u q c p M)
    (hx : pushMap u q c p (proj u M z) x ∈
      multiples D c p (Parameter.image u (fibre u M z) q) m) :
    x ∈ multiples D c p (Parameter.image u M q) (y::m) := by
  obtain ⟨a,ha,he⟩ := lift_multiples D c p _ _ (h q) hx
  change pushMap u q c p (proj u M w) a =
    pushMap u q c p (first u M e) (pushMap u q c p (proj u M z) x) at he
  rw [← push_comp,first_proj] at he
  obtain ⟨b,hb⟩ := hd q (x-a) (by rw [map_sub,he,sub_self])
  exact (mem_cons D c p).mpr ⟨b,a,ha,by rw [hb,sub_add_cancel]⟩

theorem lift_image {e : z = t*w} (h : Lifts u M c p e)
    (s : Estimate u (fibre u M z) c p l m) (q : ℕ) :
    (step u q c p M (s.refines.cons e)).range ≤ (toCut u q c p M (w::m)).range := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha⟩ := s.lift q ⟨x,rfl⟩
  obtain ⟨b,hb⟩ := h q ⟨a,rfl⟩
  exact ⟨b,by rw [step_factor u M c p e s.refines,← ha,toCut_natural,toCut_cons,hb]⟩

theorem prepend {e : z = t*w} (d : w = v*y) (h : Lifts u M c p e)
    (hd : Detects u M c p w y) (s : Estimate u (fibre u M z) c p l m) :
    Estimate u M c p (z::l) (y::m) where
  refines := s.refines.cons (show z = (t*v)*y by rw [e,d,mul_assoc])
  kernel q x hx := by
    rw [toCut_cons] at hx
    exact lift_kernel u M c p h hd q x (s.kernel q _ hx)
  lift := lift_image u M c p (Lifts.lower u M c p h d) s

end Oka.Grauert.Adic
