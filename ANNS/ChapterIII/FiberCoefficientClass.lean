module

public import ANNS.ChapterIII.FiberTwistBoundary

/-! # ANNS III.2.206–209. Classes of signed coefficients in module sheaf cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2660000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}

theorem Pairwise.twist (h : Pairwise B U A F₁) (r : Radial A) (n : ℤ) :
    Twist.HolPairs B U (coefficients A F₁ n) := h.hol r n

theorem Cocycle.relation (h : Cocycle B a A F₁) (r : Radial A) (n : ℤ) :
    Twist.Relation ((-n) • a) (coefficients A F₁ n) := by
  intro i j k x hi hj hk
  rw [transition_power]
  exact h.signed r n i j k x hi hj hk

variable (hu : iSup U = ⊤) (ha : Closed a)

def Cocycle.coefficientClass (h : Cocycle B a A F₁) (r : Radial A) (n : ℤ) :
    Twist.HOne B hu ha n :=
  Twist.derived B (Twist.frames B hu (closed_power ha (-n))) hu
    (Twist.presented B hu (closed_power ha (-n))) (h.hol.twist r n) (h.relation r n)

theorem Cocycle.coefficient_zero (h : Cocycle B a A F₁) (r : Radial A) (n : ℤ) :
    h.coefficientClass hu ha r n = 0 ↔ SolvableAt B a n (coefficients A F₁ n) :=
  (Twist.derived_zero B _ hu (Twist.presented B hu (closed_power ha (-n)))
    (h.hol.twist r n) (h.relation r n)).trans (Twist.resolves_iff B)

theorem Cocycle.vanish_iff (h : Cocycle B a A F₁) (r : Radial A) :
    (∀ n : ℤ, h.coefficientClass hu ha r n = 0) ↔ CoefficientsVanish B a A F₁ :=
  forall_congr' (fun n => h.coefficient_zero hu ha r n)

theorem Cocycle.coefficient_eq (h : Cocycle B a A F₁) (k : Cocycle B a D F₂)
    (r : Radial A) (q : Radial D) (n : ℤ) :
    h.coefficientClass hu ha r n = k.coefficientClass hu ha q n ↔
      SolvableAt B a n (fun i j x => coefficients A F₁ n i j x - coefficients D F₂ n i j x) :=
  (Twist.derived_eq B _ hu (Twist.presented B hu (closed_power ha (-n)))
    (h.hol.twist r n) (h.relation r n) (k.hol.twist q n) (k.relation q n)).trans
      (Twist.resolves_iff B)

theorem Cocycle.independent (h : Cocycle B a A F₁) (k : Cocycle B a A F₂)
    (r : Radial A) (e : Exact B a A (fun i j x w => F₁ i j x w - F₂ i j x w)) (n : ℤ) :
    h.coefficientClass hu ha r n = k.coefficientClass hu ha r n := by
  obtain ⟨s,hs,v⟩ := e
  exact (h.coefficient_eq hu ha k r r n).mpr
    ⟨_,hs.terms_hol r n,h.hol.change k.hol r hs v n⟩

theorem Cocycle.natural (h : Cocycle B a A F₁) (r : Radial A) (q : Radial D)
    (i : D ≤ A) (n : ℤ) :
    (h.restrict i).coefficientClass hu ha q n = h.coefficientClass hu ha r n := by
  refine ((h.restrict i).coefficient_eq hu ha h q r n).mpr
    ⟨0,fun _ _ _ => analyticAt_const,?_⟩
  intro j k x hj hk
  simp only [Pi.zero_apply,mul_zero,h.hol.natural r q i n j k x hj hk,sub_self]

end ANNS.ChapterIII.FiberExpansion.Overlap

