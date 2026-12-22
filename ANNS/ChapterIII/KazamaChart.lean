module

public import ANNS.ChapterIII.KazamaFundamental

/-! # ANNS III.2.199. Injective open images as coordinate charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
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

structure Cell (a : ℂ) where
  D : Set (ℂ × ℂ)
  op : IsOpen D
  small : ∃ r : ℝ,0 < r ∧ ∀ x ∈ D,x.1 ∈ annulus r (‖a‖ * r)

def cell (U : Opens ℂ) (p : 0 < r) (h : R ≤ ‖a‖*r) : Cell a :=
  ⟨patch U r R,patch_open U r R,r,p,fun _ hx => ⟨hx.1.1,hx.1.2.trans_le h⟩⟩

theorem Cell.sub (C : Cell a) : C.D ⊆ upstairs := by
  obtain ⟨_,p,h⟩ := C.small
  exact fun _ hx => from_annulus p (h _ hx)

theorem Cell.inj (C : Cell a) : InjOn (π A hu) C.D := by
  obtain ⟨_,p,h⟩ := C.small
  exact fun _ hx _ hy e => π_inj A hu p le_rfl (h _ hx) (h _ hy) e

theorem π_map_open {S : Set (ℂ × ℂ)} (h : IsOpen S) (i : S ⊆ upstairs) :
    IsOpenMap (S.domRestrict (π A hu)) := by
  intro T o
  have e : S.domRestrict (π A hu) '' T = π A hu '' (Subtype.val '' T) := by
    rw [image_image]
    rfl
  rw [e]
  exact π_open A hu (h.isOpenMap_subtypeVal T o)
    (by rintro _ ⟨x,_,rfl⟩;exact i x.property)

def region (C : Cell a) : Opens (Total A hu) :=
  ⟨π A hu '' C.D,π_open A hu C.op C.sub⟩

def parametrization (C : Cell a) : OpenPartialHomeomorph (ℂ × ℂ) (Total A hu) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (Set.InjOn.toPartialEquiv (π A hu) C.D (C.inj A hu))
    ((π_cont A hu).mono C.sub) (π_map_open A hu C.op C.sub) C.op

theorem param_source (C : Cell a) : (parametrization A hu C).source = C.D := rfl
theorem param_target (C : Cell a) :
    (parametrization A hu C).target = (region A hu C : Set (Total A hu)) := rfl
theorem param_apply (C : Cell a) (x : ℂ × ℂ) :
    parametrization A hu C x = π A hu x := rfl

def coords : H 2 ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
def localChart (C : Cell a) : Chart (Total A hu) :=
  ⟨2,(parametrization A hu C).symm.transHomeomorph coords.symm.toHomeomorph⟩

theorem chart_source (C : Cell a) :
    (localChart A hu C).e.source = (region A hu C : Set (Total A hu)) := rfl
theorem chart_target (C : Cell a) :
    (localChart A hu C).e.target = coords ⁻¹' C.D := rfl
theorem chart_inverse (C : Cell a) (v : H 2) :
    (localChart A hu C).e.symm v = π A hu (coords v) := rfl

theorem in_region (C : Cell a) (hx : x ∈ C.D) : π A hu x ∈ region A hu C :=
  ⟨x,hx,rfl⟩

theorem chart_apply (C : Cell a) (hx : x ∈ C.D) :
    (localChart A hu C).e (π A hu x) = coords.symm x :=
  congrArg coords.symm ((parametrization A hu C).left_inv hx)

theorem top_bound : A.top ≤ ‖a‖*A.m := mul_le_mul_of_nonneg_left A.gap.le A.amp.le

def firstCell (A : Windows a) (U : Opens ℂ) := cell U A.pos A.width.le
def secondCell (A : Windows a) (U : Opens ℂ) := cell U A.mpos (top_bound A)

theorem covered (v : Total A hu) : ∃ C : Cell a,v ∈ region A hu C := by
  obtain ⟨x,h,j,rfl⟩ := representative A hu v
  by_cases e : ‖x.1‖ < A.M
  · exact ⟨firstCell A ⊤,x,⟨⟨A.seam.trans_le h,e⟩,trivial⟩,rfl⟩
  exact ⟨secondCell A ⊤,x,⟨⟨A.middle.trans_le (not_lt.mp e),j⟩,trivial⟩,rfl⟩

end ANNS.ChapterIII.Kazama.Suspension

