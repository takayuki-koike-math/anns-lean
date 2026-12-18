module

public import Oka.ProductGermFibre

/-! Identification of the closed fibre of the projection with the first factor on actual local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProductGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm Cartesian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable (a : Atlas A) (b : Atlas B) {x : X} {y : Y}
variable {I J : Type} {f : X → ℂ} {g : Y → ℂ} {H : X × Y → ℂ}

theorem atRight_snd (x : X) (y : Y) (s : baseStalk B y) :
    atRight a b x y (snd a b x y s) = scalar a x (eval (unthick B) y s) := by
  obtain ⟨g,h⟩ := represents s
  have e : eval (unthick B) y s = g y := h.eval
  rw [e]
  exact (rep_atRight a b (rep_snd a b x h)).unique (rep_const a _)

theorem kernel_atRight (x : X) (y : Y) :
    RingHom.ker (atRight a b x y) = over a b x y := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr ?_)
  · intro s hs
    have h := slice_difference a b s
    rw [RingHom.mem_ker.mp hs,map_zero,sub_zero] at h
    exact h
  · intro s hs
    change atRight a b x y (snd a b x y s) = 0
    rw [atRight_snd,(mem_maximal (unthick B) s).mp hs,map_zero]

def closedFibre (x : X) (y : Y) :
    P a b x y ⧸ over a b x y ≃+* baseStalk A x :=
  (Ideal.quotEquivOfEq (kernel_atRight a b x y).symm).trans
    (RingHom.quotientKerEquivOfSurjective fun s => ⟨_,retractRight a b x y s⟩)

theorem closedFibre_mk (s : P a b x y) :
    closedFibre a b x y (Ideal.Quotient.mk _ s) = atRight a b x y s := rfl

theorem closedFibre_symm (x : X) (y : Y) (s : baseStalk A x) :
    (closedFibre a b x y).symm s = Ideal.Quotient.mk _ (fst a b x y s) := by
  apply (closedFibre a b x y).injective
  rw [RingEquiv.apply_symm_apply,closedFibre_mk,retractRight]
end Oka.Grauert.ProductGerm
