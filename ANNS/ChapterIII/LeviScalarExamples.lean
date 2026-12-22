module

public import ANNS.ChapterIII.LeviScalar
public import ANNS.ChapterI.ConvexExamples

/-! # ANNS III.2.85. Scalar strict composition, all three instances of Example I.4.8 and the constant counterexample. -/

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

variable {I : Set ℝ} {q : ℝ → ℝ}

theorem scalar_convex (hu : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hs : StrictOn U (Plane.ofReal f)) (hi : IsOpen I) (h : MapsTo f U I)
    (hq : ContDiffOn ℝ 2 q I) (hm : MonotoneOn q I)
    (hp : ∀ t ∈ I,Convexity.StrictlyConvexAt q t) :
    StrictOn U (Plane.ofReal (q ∘ f)) := by
  intro x hx
  have hd := hq.contDiffAt (hi.mem_nhds (h hx))
  have h' := (ChapterI.proposition_4_7_ii hi hq (h hx)).mp (hp _ (h hx)) 1 one_ne_zero
  rw [Convexity.hessian_real_apply hd,one_pow,one_mul] at h'
  exact scalar_strict (hf.contDiffAt (hu.mem_nhds hx)) hd (hs _ hx)
    (positive_deriv hi hm (h hx) h') h'.le

theorem scalar_examples (hu : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hs : StrictOn U (Plane.ofReal f)) (hi : IsOpen I) (h : MapsTo f U I)
    (hq : ConvexExamples.Properties q I) :
    StrictOn U (Plane.ofReal (q ∘ f)) :=
  scalar_convex hu hf hs hi h (hq.1.of_le (by simp)) hq.2.1.monotoneOn hq.2.2.1

open ConvexExamples

theorem example_4_8 (hu : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hs : StrictOn U (Plane.ofReal f)) :
    StrictOn U (Plane.ofReal (logOneAddExp ∘ f)) ∧
    (∀ a : ℝ,0 < a → MapsTo f U (Ioi (Real.log a / a)) →
      StrictOn U (Plane.ofReal (exponentialPerturbation a ∘ f))) ∧
    (∀ b : ℝ,0 < b → b < 1 → MapsTo f U (Ioi (b ^ (1/(1-b)))) →
      StrictOn U (Plane.ofReal (powerPerturbation b ∘ f))) :=
  ⟨scalar_examples hu hf hs isOpen_univ (mapsTo_univ _ _) ChapterI.example_4_8_i,
    fun _ ha h ↦ scalar_examples hu hf hs isOpen_Ioi h (ChapterI.example_4_8_ii ha),
    fun _ hb hb' h ↦ scalar_examples hu hf hs isOpen_Ioi h (ChapterI.example_4_8_iii hb hb')⟩

theorem constant_counterexample [NeZero n] (q : ℝ → ℝ) (c : ℝ) (x : H n) :
    ¬StrictAt (Plane.ofReal (q ∘ fun _ ↦ c)) x := by
  intro hs
  have h := (strict_at (f := fun _ ↦ q c) (x := x) contDiffAt_const).mp hs
    (1 : H n) one_ne_zero
  simp [quad,sndD] at h

end ANNS.ChapterIII.Plurisubharmonic.Chain
