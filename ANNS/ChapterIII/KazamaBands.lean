module

public import ANNS.ChapterIII.KazamaCoboundary

/-! # ANNS III.2.199. Compact-open holomorphic sections on the four product charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}

abbrev patch (U : Opens ℂ) (r R : ℝ) := annulus r R ×ˢ (U : Set ℂ)

theorem patch_open (U : Opens ℂ) (r R : ℝ) : IsOpen (patch U r R) :=
  (annulus_open r R).prod U.isOpen

def sections (U : Opens ℂ) (r R : ℝ) : Submodule ℂ C(↥(patch U r R),ℂ) where
  carrier := {f | ∃ F, Regular U r R F ∧ ∀ x : patch U r R, f x = F x.val}
  zero_mem' := ⟨0,fun _ _ => analyticAt_const,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨F,hf,ef⟩ ⟨G,hg,eg⟩
    exact ⟨F + G,hf.add hg,fun x => congrArg₂ (· + ·) (ef x) (eg x)⟩
  smul_mem' := by
    rintro a f ⟨F,hf,ef⟩
    exact ⟨fun x => a*F x,fun x hx => analyticAt_const.mul (hf x hx),
      fun x => congrArg (a * ·) (ef x)⟩

def Band (U : Opens ℂ) (r R : ℝ) := ↥(sections U r R)

instance (U : Opens ℂ) (r R : ℝ) : AddCommGroup (Band U r R) := (sections U r R).addCommGroup
instance (U : Opens ℂ) (r R : ℝ) : Module ℂ (Band U r R) := (sections U r R).module
instance (U : Opens ℂ) (r R : ℝ) : TopologicalSpace (Band U r R) :=
  inferInstanceAs (TopologicalSpace ↥(sections U r R))
instance (U : Opens ℂ) (r R : ℝ) : IsTopologicalAddGroup (Band U r R) :=
  inferInstanceAs (IsTopologicalAddGroup ↥(sections U r R))
instance (U : Opens ℂ) (r R : ℝ) : ContinuousSMul ℂ (Band U r R) :=
  inferInstanceAs (ContinuousSMul ℂ ↥(sections U r R))
instance (U : Opens ℂ) (r R : ℝ) : T2Space (Band U r R) :=
  inferInstanceAs (T2Space ↥(sections U r R))

def readBand : Band U r R →L[ℂ] C(↥(patch U r R),ℂ) := (sections U r R).subtypeL

theorem witness (f : Band U r R) :
    ∃ F, Regular U r R F ∧ ∀ x : patch U r R, readBand f x = F x.val :=
  (show sections U r R from f).property

def rep (f : Band U r R) : ℂ × ℂ → ℂ := (witness f).choose
theorem regular_rep (f : Band U r R) : Regular U r R (rep f) := (witness f).choose_spec.1
theorem read_eq (f : Band U r R) (x : patch U r R) : readBand f x = rep f x.val :=
  (witness f).choose_spec.2 x

def put (h : Regular U r R F) : Band U r R :=
  ⟨⟨fun x => F x.val,continuousOn_iff_continuous_domRestrict.mp h.continuousOn⟩,F,h,fun _ => rfl⟩

theorem read_put (h : Regular U r R F) (x : patch U r R) : readBand (put h) x = F x.val := rfl

theorem band_ext {f g : Band U r R} (h : ∀ x,readBand f x = readBand g x) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

theorem continuous_band {X : Type} [TopologicalSpace X] {f : X → Band U r R}
    (h : Continuous (fun x => readBand (f x))) : Continuous f := by
  change Continuous (fun x => (show sections U r R from f x))
  exact continuous_induced_rng.mpr h

end ANNS.ChapterIII.Kazama.Suspension

