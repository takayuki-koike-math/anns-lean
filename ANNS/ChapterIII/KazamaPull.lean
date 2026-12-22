module

public import ANNS.ChapterIII.KazamaBandMean

/-! # ANNS III.2.199. Continuous change of charts, restriction and constant extension -/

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

def inBand (r R : ℝ) (f : Space U) : Band U r R :=
  put (only_fibre (analytic f) r R)

theorem read_inBand (r R : ℝ) (f : Space U) (x : patch U r R) :
    readBand (inBand r R f) x = values U f ⟨x.val.2,x.property.2⟩ :=
  extend_eq _ x.property.2

def embed (r R : ℝ) : Space U →L[ℂ] Band U r R where
  toFun := inBand r R
  map_add' f g := by
    apply band_ext
    intro x
    simp only [map_add,ContinuousMap.add_apply,read_inBand]
  map_smul' a f := by
    apply band_ext
    intro x
    simp only [map_smul,ContinuousMap.smul_apply,read_inBand,RingHom.id_apply]
  cont := by
    let π : C(↥(patch U r R),↥U) := ⟨fun x => ⟨x.val.2,x.property.2⟩,
      (continuous_snd.comp continuous_subtypeVal).subtype_mk _⟩
    apply continuous_band
    exact ((ContinuousMap.compCLM ℂ ℂ π).comp (values U)).continuous.congr
      (fun f => ContinuousMap.ext (fun x => (read_inBand _ _ f x).symm))

theorem read_embed (f : Space U) (x : patch U r R) :
    readBand (embed r R f) x = values U f ⟨x.val.2,x.property.2⟩ :=
  read_inBand r R f x

structure Fits (a : ℂ) (s t r R : ℝ) : Prop where
  nz : a ≠ 0
  left : r ≤ ‖a‖*s
  right : ‖a‖*t ≤ R

theorem Fits.point (k : Fits a s t r R) (hz : z ∈ annulus s t) :
    a*z ∈ annulus r R := by
  rw [annulus,mem_ofPred_eq,norm_mul]
  have p := norm_pos_iff.mpr k.nz
  exact ⟨k.left.trans_lt (mul_lt_mul_of_pos_left hz.1 p),
    (mul_lt_mul_of_pos_left hz.2 p).trans_le k.right⟩

def liftBand (k : Fits a s t r R) (v : MapsTo (u * ·) (V : Set ℂ) U) :
    C(↥(patch V s t),↥(patch U r R)) :=
  ⟨fun x => ⟨twist a u x.val,k.point x.property.1,v x.property.2⟩,
    ((show Differentiable ℂ (twist a u) from twist_diff a u).continuous.comp
      continuous_subtypeVal).subtype_mk _⟩

def pullFn (k : Fits a s t r R) (v : MapsTo (u * ·) (V : Set ℂ) U)
    (f : Band U r R) : Band V s t :=
  put (F:=rep f ∘ twist a u) (analyticOnNhd_of_differentiableOn (patch_open V s t)
    ((regular_rep f).differentiableOn.comp (fun x _ => (twist_diff a u x).differentiableWithinAt)
      (fun _ hx => ⟨k.point hx.1,v hx.2⟩)))

theorem read_pullFn (k : Fits a s t r R) (v : MapsTo (u * ·) (V : Set ℂ) U)
    (f : Band U r R) (x : patch V s t) :
    readBand (pullFn k v f) x = readBand f (liftBand k v x) :=
  (read_eq f (liftBand k v x)).symm

def pull (k : Fits a s t r R) (v : MapsTo (u * ·) (V : Set ℂ) U) :
    Band U r R →L[ℂ] Band V s t where
  toFun := pullFn k v
  map_add' f g := by
    apply band_ext
    intro x
    simp only [map_add,ContinuousMap.add_apply,read_pullFn]
  map_smul' a f := by
    apply band_ext
    intro x
    simp only [map_smul,ContinuousMap.smul_apply,read_pullFn,RingHom.id_apply]
  cont := by
    apply continuous_band
    exact ((ContinuousMap.compCLM ℂ ℂ (liftBand k v)).comp readBand).continuous.congr
      (fun f => ContinuousMap.ext (fun x => (read_pullFn k v f x).symm))

theorem read_pull (k : Fits a s t r R) (v : MapsTo (u * ·) (V : Set ℂ) U)
    (f : Band U r R) (x : patch V s t) :
    readBand (pull k v f) x = readBand f (liftBand k v x) :=
  read_pullFn k v f x

theorem fits_one (l : r ≤ s) (j : t ≤ R) : Fits 1 s t r R :=
  ⟨one_ne_zero,by simpa,by simpa⟩

theorem one_maps (e : V ≤ U) : MapsTo ((1:ℂ) * ·) (V : Set ℂ) U := by
  intro z hz
  simpa using (show z ∈ U from e hz)

def restrictBand (l : r ≤ s) (j : t ≤ R) (e : V ≤ U) : Band U r R →L[ℂ] Band V s t :=
  pull (fits_one l j) (one_maps e)

theorem read_restrict (l : r ≤ s) (j : t ≤ R) (e : V ≤ U) (f : Band U r R)
    (x : patch V s t) : readBand (restrictBand l j e f) x =
      readBand f ⟨x.val,⟨l.trans_lt x.property.1.1,x.property.1.2.trans_le j⟩,e x.property.2⟩ := by
  unfold restrictBand
  rw [read_pull]
  apply congrArg (readBand f)
  apply Subtype.ext
  change ((1:ℂ)*x.val.1,1*x.val.2) = x.val
  rw [one_mul,one_mul]

end ANNS.ChapterIII.Kazama.Suspension

