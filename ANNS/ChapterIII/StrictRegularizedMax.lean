module

public import ANNS.ChapterIII.LeviMultiPositive
public import ANNS.ChapterI.RegularizedMax

/-! # ANNS III.2.85. Differentiating the translation rule of the regularized maximum in Example I.4.9. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Chain

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

open Strict ANNS

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : H n → E} {χ : E → ℝ}

open ANNS.ChapterIII.Gradient.Complexification

variable {G : H n → R m} {q : R m → ℝ} {p : R m} {D₀ : Set (R m)}

theorem translation_sum (hq : DifferentiableAt ℝ q p)
    (ha : ∀ t : ℝ, q (p + t • (1 : R m)) = q p+t) :
    ∑ i,coeff q p i = 1 := by
  have he := ray_deriv hq (1 : R m)
  rw [show (fun t : ℝ ↦ q (p + t • (1 : R m))) = fun t ↦ q p+t from funext ha,
    first_sum] at he
  simpa using he.symm

open RegularizedMax

variable (K : Kernel ε)

def reg (p : R 2) : ℝ := K.regularized (p 0,p 1)

theorem reg_smooth : ContDiff ℝ ∞ (reg K) :=
  K.contDiff_regularized.comp ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).prodMk
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1))

theorem reg_mono : Monotone (reg K) :=
  fun _ _ h ↦ K.monotone_regularized ⟨h 0,h 1⟩

theorem reg_convex : ConvexOn ℝ univ (reg K) := by
  refine ⟨convex_univ,?_⟩
  intro p _ q _ s t hs ht h
  exact K.convexOn_regularized.2 (x := (p 0,p 1)) (y := (q 0,q 1)) trivial trivial hs ht h

theorem reg_sum (p : R 2) : ∑ i,coeff (reg K) p i = 1 := by
  apply translation_sum ((reg_smooth K).differentiable (by simp) p)
  intro t
  simpa [reg] using K.regularized_add (p 0,p 1) t

theorem example_4_9 (hu : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hp : StrictOn U (Plane.ofReal f)) (hs : StrictOn U (Plane.ofReal g)) :
    StrictOn U (Plane.ofReal (fun x ↦ K.regularized (f x,g x))) := by
  let P : H n → R 2 := fun x ↦ ![f x,g x]
  have hP : ContDiffOn ℝ 2 P U := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact hf
    · exact hg
  have h : ∀ i,StrictOn U (Plane.ofReal (component P i)) := by
    intro i
    fin_cases i
    · exact hp
    · exact hs
  exact strict_multi hu hP h isOpen_univ ((reg_smooth K).of_le (by simp)).contDiffOn
    (reg_convex K) ((reg_mono K).monotoneOn _) (mapsTo_univ _ _)
    (fun x _ ↦ by rw [reg_sum]; exact zero_lt_one)

end ANNS.ChapterIII.Plurisubharmonic.Chain
