module

public import ANNS.ChapterIII.CuspSimple
public import ANNS.ChapterIII.EffectiveResolution

/-! # ANNS III.2.73. The SNC assertion and the three-step log resolution of (y² − x³), without a principalization hypothesis. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Cusp

open PlaneCusp Panel Principal Cartier Cartier.Pullback LocalEquation Fractions Twist
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

attribute [local instance] Center.separated Center.countable

open Crossings

theorem final_support : Weil.support D₃ = S₃ := by
  rw [← total_eq,transform_support Node.A.manifold A₂.smooth (modification.full A₂.smooth)
    (single_effective divisorC),single_support]

theorem final_effective : Weil.Effective D₃ := by
  rw [← total_eq]
  exact transform_effective _ _ _ (single_effective divisorC)

theorem contributes {P : Weil.Component A₂.up.object} (h : D₃.val P ≠ 0) :
    P = C₃ ∨ P = E₁ ∨ P = E₂ ∨ P = E₃ := by
  by_contra! hn
  rw [third_divisor] at h
  apply h
  change (single C₃).val P + (2 : ℤ) • (single E₁).val P +
    (3 : ℤ) • (single E₂).val P + (6 : ℤ) • (single E₃).val P = 0
  simp [single_apply,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2]

theorem snc : HasSNC D₃ := by
  apply (snc_iff A₂.smooth final_effective).mpr
  constructor
  · rw [final_support]
    exact normal₃
  intro P hp p h
  refine ⟨1,?_⟩
  rcases contributes hp with rfl|rfl|rfl|rfl
  · exact c₃_smooth p h
  · exact e₁_smooth p h
  · exact e₂_smooth p h
  exact smooth_exceptional A₂.center p h

abbrev idealF := DefiningIdeal.generated (R := plane) (fun _ : Fin 1 ↦ equation)

theorem supportF : idealF.support = divisorC.val := by
  change idealF.support = PlaneCusp.curve
  rw [zero_locus]
  ext p
  rw [idealF,DefiningIdeal.generated_support,mem_zerosOf]
  exact ⟨fun h ↦ h 0,fun h _ ↦ h⟩

theorem pulled_ideal :
    ∃ L : Cartier.Divisor A₂.up.object, DefinesIdeal (extendIdeal π₃ idealF) L ∧
      toWeil A₂.smooth L = D₃ := by
  have hd := global_effective regular_equation
  have h := isTotal modification.target modification.source (modification.full A₂.smooth)
    (Cartier.principal plane ⊤ (liftUnit regular_equation))
  refine ⟨_,⟨h.effective hd,?_⟩,?_⟩
  · rw [h.ideal_eq hd,global_ideal hd regular_equation rfl]
  rw [← transform_cartier Node.A.manifold A₂.smooth]
  change pull₃ (Principal.divisor Node.A.manifold (liftUnit regular_equation)) = D₃
  rw [divisor_cusp]
  exact total_eq

theorem example_2_73 : LogResolution idealF π₃ := by
  obtain ⟨L,hL,_⟩ := pulled_ideal
  have he : Simple A₂.up.object S₃ := final_support ▸ snc.2
  have hx : PlaneCusp.origin ∈ divisorC.val := show (0 : ℂ)^2 = 0^3 by norm_num
  have b : Modules.Invertible idealF.asModule := by
    rw [idealF,← global_ideal (global_effective regular_equation) regular_equation rfl]
    exact ideal_rank _
  have hf := (coherent_of_invertible modification.target b).1
  refine resolve_of_steps (analytic_support _ hf) ((nonzero_of_invertible b).dense Node.A.manifold hf)
    A₂.smooth (stages (supportF.ge hx)) ⟨hL.invertible,?_⟩
  rw [supportF]
  exact he

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
