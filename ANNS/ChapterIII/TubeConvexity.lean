module

public import ANNS.ChapterIII.TubeHessian

/-! # ANNS III.2.85. Convexity and local strict convexity are precisely the two plurisubharmonicity conditions on the tube. -/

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

def tube (D₀ : Set (R m)) : Set (H m) := reVec m ⁻¹' D₀

theorem tube_open (ho : IsOpen D₀) : IsOpen (tube D₀) := ho.preimage (reVec m).continuous

theorem tube_smooth {l : ℕ∞ω} (hq : ContDiffOn ℝ l q D₀) :
    ContDiffOn ℝ l (q ∘ reVec m) (tube D₀) :=
  hq.comp (reVec m).contDiff.contDiffOn (fun _ h ↦ h)

theorem tube_convex (ho : IsOpen D₀) (hc : Convex ℝ D₀) (hq : ContDiffOn ℝ 2 q D₀) :
    Psh (tube D₀) (Plane.ofReal (q ∘ reVec m)) ↔ ConvexOn ℝ D₀ q := by
  rw [proposition_2_81 (tube_open ho) (tube_smooth hq),ChapterI.proposition_4_7_i ho hc hq]
  constructor
  · intro h p hp v
    have hz : includeReal m p ∈ tube D₀ := hp
    have he := (psd ((tube_smooth hq).contDiffAt ((tube_open ho).mem_nhds hz))).mp
      (h _ hz) (includeReal m v)
    rw [tube_quad (hq.contDiffAt (ho.mem_nhds (show reVec m _ ∈ D₀ from hz))),re_section,re_section,re_imag,
      map_zero,add_zero] at he
    linarith
  intro h z hz
  apply (psd ((tube_smooth hq).contDiffAt ((tube_open ho).mem_nhds hz))).mpr
  intro v
  rw [tube_quad (hq.contDiffAt (ho.mem_nhds (show reVec m _ ∈ D₀ from hz)))]
  exact div_nonneg (add_nonneg (h _ hz _) (h _ hz _)) (by norm_num)

theorem tube_strict (ho : IsOpen D₀) (hq : ContDiffOn ℝ 2 q D₀) :
    StrictOn (tube D₀) (Plane.ofReal (q ∘ reVec m)) ↔
      ∀ p ∈ D₀,Convexity.StrictlyConvexAt q p := by
  constructor
  · intro h p hp
    apply (strict_tuple (hq.contDiffAt (ho.mem_nhds hp))).mpr
    intro v hv
    have hz : includeReal m p ∈ tube D₀ := hp
    have hv' : includeReal m v ≠ 0 := fun he ↦ hv
      ((re_section v).symm.trans ((congrArg (reVec m) he).trans (map_zero _)))
    have he := (strict_at ((tube_smooth hq).contDiffAt ((tube_open ho).mem_nhds hz))).mp
      (h _ hz) (includeReal m v) hv'
    rw [tube_quad (hq.contDiffAt (ho.mem_nhds (show reVec m _ ∈ D₀ from hz))),re_section,re_section,re_imag,
      map_zero,add_zero] at he
    linarith
  intro h z hz
  have hd := hq.contDiffAt (ho.mem_nhds (show reVec m z ∈ D₀ from hz))
  have hp := (strict_tuple hd).mp (h _ hz)
  have hn (w : R m) : 0 ≤ Convexity.hessian q (reVec m z) w w := by
    by_cases hw : w = 0
    · simp [hw]
    exact (hp w hw).le
  apply (strict_at (hd.comp z (reVec m).contDiff.contDiffAt)).mpr
  intro v hv
  rw [tube_quad hd]
  refine div_pos ?_ (by norm_num)
  rcases re_ne hv with hh|hh
  · exact add_pos_of_pos_of_nonneg (hp _ hh) (hn _)
  exact add_pos_of_nonneg_of_pos (hn _) (hp _ hh)

end ANNS.ChapterIII.Plurisubharmonic.Chain
