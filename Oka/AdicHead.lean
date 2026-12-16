module

public import Oka.AdicEstimate

/-! Separating the first principal quotient from all remaining generators. -/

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


abbrev first (e : z = t*w) : fibre u M z ⟶ fibre u M w :=
  reduce T (𝟙 M) (pull_factor u e)

theorem first_proj (e : z = t*w) :
    proj u M z ≫ first u M e = proj u M w := by
  rw [first,proj,π_reduce,Category.id_comp]

theorem first_first (e : z = t*w) (d : w = v*y) :
    first u M e ≫ first u M d = first u M (show z = (t*v)*y by rw [e,d,mul_assoc]) := by
  rw [← cancel_epi (proj u M z),← Category.assoc,first_proj,first_proj,first_proj]

theorem step_factor (e : z = t*w) (h : Refines l m) (q : ℕ)
    (x : E u q c p (Q u (fibre u M z) l)) :
    step u q c p M (h.cons e) x =
      pushMap u q c p (arrow u (first u M e) (Refines.refl m))
        (step u q c p (fibre u M z) h x) := by
  rw [step_cons u q c p h e,step,← push_comp,arrow_comp,Category.id_comp]

def Lifts (e : z = t*w) : Prop :=
  ∀ q, (pushMap u q c p (first u M e)).range ≤ (pushMap u q c p (proj u M w)).range

def Detects (w y : Coeff S ⊤) : Prop :=
  ∀ q (x : E u q c p M), pushMap u q c p (proj u M w) x = 0 →
    x ∈ (scale D c (Parameter.image u M q) p y).range

theorem Lifts.lower {e : z = t*w} (h : Lifts u M c p e) (d : w = v*y) :
    Lifts u M c p (show z = (t*v)*y by rw [e,d,mul_assoc]) := by
  intro q
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha⟩ := h q ⟨x,rfl⟩
  exact ⟨a,by rw [← first_first u M e d,push_comp,← ha,← push_comp,first_proj]⟩

end Oka.Grauert.Adic
