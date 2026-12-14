module

public import ANNS.ChapterI.AnnularLaurent

/-! # Exercise I.6. The three spaces of sections and the difference map -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

open Metric Complex
open ANNS.AnnularCauchy
open scoped ContDiff
namespace ANNS.SphereDifference

inductive Kind
  | hol
  | smooth
  | locallyConstant

def Regular : Kind → (ℂ → ℂ) → ℂ → Prop
  | .hol, f, z => DifferentiableAt ℂ f z
  | .smooth, f, z => ContDiffAt ℝ ∞ f z
  | .locallyConstant, f, z => ∀ᶠ w in 𝓝 z, f w=f z

variable {f g : ℂ → ℂ} {z : ℂ} {k : Kind} {s : Set ℂ}

theorem constant_regular (k : Kind) (c z : ℂ) : Regular k (fun _ ↦ c) z := by
  cases k
  · exact differentiableAt_const _
  · exact contDiffAt_const
  · exact Eventually.of_forall fun _ ↦ rfl

theorem Regular.add (hf : Regular k f z) (hg : Regular k g z) : Regular k (f+g) z := by
  cases k <;> unfold Regular at *
  · exact hf.add hg
  · exact hf.add hg
  · filter_upwards [hf,hg] with w a b
    simp [a,b]

theorem Regular.smul (hf : Regular k f z) (c : ℂ) : Regular k (c • f) z := by
  cases k <;> unfold Regular at *
  · exact hf.const_smul c
  · exact hf.const_smul c
  · filter_upwards [hf] with w a
    simp [a]

theorem Regular.invArg (hz : z ≠ 0) (hf : Regular k f z⁻¹) :
    Regular k (fun w ↦ f w⁻¹) z := by
  cases k <;> unfold Regular at *
  · exact hf.comp z (differentiableAt_id.inv hz)
  · exact hf.comp z (contDiffAt_id.inv hz)
  · exact (continuousAt_inv₀ hz).eventually hf

theorem Regular.congr (hf : Regular k f z) (he : g =ᶠ[𝓝 z] f) : Regular k g z := by
  cases k <;> unfold Regular at *
  · exact hf.congr_of_eventuallyEq he
  · exact hf.congr_of_eventuallyEq he
  · filter_upwards [hf,he] with w hw hw'
    exact hw'.trans (hw.trans he.eq_of_nhds.symm)

/-- Values off the domain of a representative are forgotten. -/
def space (k : Kind) (s : Set ℂ) : Submodule ℂ (s → ℂ) where
  carrier := {u | ∃ f : ℂ → ℂ, (∀ z ∈ s, Regular k f z) ∧ ∀ z : s, u z=f z}
  zero_mem' := ⟨fun _ ↦ 0,fun z _ ↦ constant_regular k 0 z,fun _ ↦ rfl⟩
  add_mem' := by
    rintro u v ⟨f,hf,e⟩ ⟨g,hg,d⟩
    exact ⟨f+g,fun z hz ↦ (hf z hz).add (hg z hz),fun z ↦ by simp [e,d]⟩
  smul_mem' := by
    rintro c u ⟨f,hf,e⟩
    exact ⟨c • f,fun z hz ↦ (hf z hz).smul c,fun z ↦ by simp [e]⟩

def sec (f : ℂ → ℂ) (hf : ∀ z ∈ s, Regular k f z) : space k s :=
  ⟨fun z ↦ f z, f,hf,fun _ ↦ rfl⟩

def const (k : Kind) (s : Set ℂ) (c : ℂ) : space k s :=
  sec (fun _ ↦ c) fun z _ ↦ constant_regular k c z

variable {r R : ℝ}

def leftCoord (z : annulus r R) : ball (0 : ℂ) R :=
  ⟨z,by rw [mem_ball,dist_zero_right];exact z.property.2⟩

def rightCoord (hr : 0<r) (z : annulus r R) : ball (0 : ℂ) r⁻¹ :=
  ⟨(z:ℂ)⁻¹,inv_mem_disc hr z.property.1⟩

abbrev Pair (k : Kind) (r R : ℝ) := space k (ball 0 R) × space k (ball 0 r⁻¹)

def delta (k : Kind) (hr : 0<r) (R : ℝ) : Pair k r R →ₗ[ℂ] space k (annulus r R) where
  toFun u := ⟨fun z ↦ -u.1.val (leftCoord z)+u.2.val (rightCoord hr z),by
    obtain ⟨f,hf,e⟩ := u.1.property
    obtain ⟨g,hg,d⟩ := u.2.property
    refine ⟨(-1:ℂ) • f + (fun w : ℂ ↦ g w⁻¹),fun z hz ↦ ?_,fun z ↦ ?_⟩
    · exact ((hf z (leftCoord (⟨z,hz⟩ : annulus r R)).property).smul _).add
        (Regular.invArg (norm_pos_iff.mp (hr.trans hz.1)) (hg _ (inv_mem_disc hr hz.1)))
    · simp [e,d,leftCoord,rightCoord]⟩
  map_add' := by intros;apply Subtype.ext; funext; simp; ring
  map_smul' := by intros;apply Subtype.ext; funext; simp; ring

theorem mem_ker (hr : 0<r) (u : Pair k r R) :
    u ∈ LinearMap.ker (delta k hr R) ↔
      ∀ z : annulus r R, u.1.val (leftCoord z)=u.2.val (rightCoord hr z) := by
  rw [LinearMap.mem_ker,Subtype.ext_iff,funext_iff]
  change (∀ z, -u.1.val (leftCoord z)+u.2.val (rightCoord hr z)=0) ↔ _
  simp [neg_add_eq_zero]

theorem diagonal_mem (k : Kind) (hr : 0<r) (R : ℝ) (c : ℂ) :
    (const k (ball 0 R) c,const k (ball 0 r⁻¹) c) ∈ LinearMap.ker (delta k hr R) :=
  (mem_ker hr _).mpr fun _ ↦ rfl

end ANNS.SphereDifference
