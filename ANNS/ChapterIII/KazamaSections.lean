module

public import ANNS.ChapterIII.KazamaMayerVietoris

/-! # ANNS III.2.199. Values and complex scalars for the unit module on the actual quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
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
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}

abbrev base := OkaSpace.analytic (complexSpace A hu)

abbrev O (W : Opens (Total A hu)) :=
  Sec (SheafOfModules.unit (base A hu).R) W

def asRing (f : O A hu W) : (atlas A hu).Ring W := f

def pointValue (f : O A hu W) (x : W) : ℂ := (asRing A hu f).val x

theorem extO {f g : O A hu W} (e : ∀ x,pointValue A hu f x = pointValue A hu g x) : f = g :=
  show asRing A hu f = asRing A hu g from Subtype.ext (funext e)

theorem pointValue_add (f g : O A hu W) (x : W) :
    pointValue A hu (f+g) x = pointValue A hu f x + pointValue A hu g x := rfl

theorem pointValue_sub (f g : O A hu W) (x : W) :
    pointValue A hu (f-g) x = pointValue A hu f x - pointValue A hu g x := rfl

theorem pointValue_smul (z : ℂ) (f : O A hu W) (x : W) :
    pointValue A hu (z • f) x = z * pointValue A hu f x := rfl

theorem pointValue_res (h : L ≤ W) (f : O A hu W) (x : L) :
    pointValue A hu (rst (ringModule A hu) h f) x =
      pointValue A hu f ⟨x.val,h x.property⟩ := rfl

def before (f : O A hu W) : ℂ × ℂ → ℂ := Atlas.extend (asRing A hu f) ∘ π A hu

theorem before_eq (f : O A hu W) (h : π A hu x ∈ W) :
    before A hu f x = pointValue A hu f ⟨π A hu x,h⟩ :=
  Atlas.extend_eq (asRing A hu f) ⟨π A hu x,h⟩

theorem before_hol (f : O A hu W) (hx : x ∈ upstairs) (h : π A hu x ∈ W) :
    AnalyticAt ℂ (before A hu f) x :=
  (good_iff A hu _ hx).mp (Atlas.extend_good (asRing A hu f) h)

def realize (C : Cell a) (h : AnalyticOnNhd ℂ F C.D) : O A hu (region A hu C) :=
  makeSection A hu C h

theorem realize_eval (C : Cell a) (h : AnalyticOnNhd ℂ F C.D) (hx : x ∈ C.D) :
    pointValue A hu (realize A hu C h) ⟨π A hu x,in_region A hu C hx⟩ = F x :=
  makeSection_at A hu C h hx

theorem band_regular (f : O A hu W) (p : 0 < r)
    (m : MapsTo (π A hu) (patch U r R) W) : Regular U r R (before A hu f) :=
  fun _ hx => before_hol A hu f (from_annulus p hx.1) (m hx)

def readPatch (W : Opens (Total A hu)) (p : 0 < r)
    (m : MapsTo (π A hu) (patch U r R) W) : O A hu W →ₗ[ℂ] Band U r R where
  toFun f := put (band_regular A hu f p m)
  map_add' f g := by
    apply band_ext
    intro x
    simp only [read_put,map_add,ContinuousMap.add_apply,before_eq A hu _ (m x.property),
      pointValue_add]
  map_smul' z f := by
    apply band_ext
    intro x
    simp only [read_put,map_smul,ContinuousMap.smul_apply,before_eq A hu _ (m x.property),
      pointValue_smul,RingHom.id_apply,smul_eq_mul]

theorem readPatch_apply (p : 0 < r) (m : MapsTo (π A hu) (patch U r R) W)
    (f : O A hu W) (x : patch U r R) :
    readBand (readPatch A hu W p m f) x =
      pointValue A hu f ⟨π A hu x.val,m x.property⟩ := before_eq A hu f (m x.property)

end ANNS.ChapterIII.Kazama.Suspension
