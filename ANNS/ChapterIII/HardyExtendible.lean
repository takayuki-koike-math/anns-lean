module

public import ANNS.ChapterIII.HardyTrace

/-! # ANNS III.1.24–27. The normed space of functions extending to a neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set E} {U : Set E} {r ρ : ℝ} {f g : E × W ι → ℂ}

abbrev RegularOn (K : Set E) (r : ℝ) (f : E × W ι → ℂ) :=
  AnalyticOnNhd ℂ f (K ×ˢ closedBall 0 r)

theorem slice_regular (hf : RegularOn K r f) {x : E} (hx : x ∈ K) :
    AnalyticOnNhd ℂ (fun w ↦ f (x,w)) (closedBall 0 r) :=
  fun w hw ↦ (hf (x,w) ⟨hx,hw⟩).comp (f := fun w ↦ (x,w)) (analyticAt_const.prod analyticAt_id)

def slices (hr : 0 < r) (hf : RegularOn K r f) : C(↥K,L2 ι) :=
  let b := fun x : K ↦ boundary hr.le (slice_regular hf x.property)
  have hc : Continuous b := ContinuousMap.continuous_of_continuous_uncurry b
    (hf.continuousOn.comp_continuous (f := fun t : K × S ι ↦ (t.1.val,r • t.2.val))
      (by fun_prop) (fun t ↦ ⟨t.1.property,sphere_mem hr.le t.2⟩))
  ⟨fun x ↦ trace hr.le (slice_regular hf x.property),(traceL r).continuous.comp hc⟩

theorem slices_apply (hr : 0 < r) (hf : RegularOn K r f) (x : K) :
    slices hr hf x = trace hr.le (slice_regular hf x.property) := rfl

theorem slices_zero (K : Set E) (ι : Type) [Fintype ι] (hr : 0 < r) :
    slices (K := K) (ι := ι) hr (f := 0) (fun _ _ ↦ analyticAt_const) = 0 := by
  ext x : 1
  exact map_zero (traceL (ι := ι) r)

theorem slices_add (hr : 0 < r) (hf : RegularOn K r f) (hg : RegularOn K r g) :
    slices hr (hf.add hg) = slices hr hf + slices hr hg := by
  ext x : 1
  exact map_add (traceL r) (boundary hr.le (slice_regular hf x.property))
    (boundary hr.le (slice_regular hg x.property))

theorem slices_smul (hr : 0 < r) (c : ℂ) (hf : RegularOn K r f) :
    slices hr (f := c • f) (fun x hx ↦ analyticAt_const.smul (hf x hx)) = c • slices hr hf := by
  ext x : 1
  exact map_smul (traceL r) c (boundary hr.le (slice_regular hf x.property))

/-- Boundary data of functions holomorphic on a neighbourhood of K × closedBall(0,r).
For (113) take K to be the closure of the bounded domain U. -/
def extendible (K : Set E) (ι : Type) [Fintype ι] (hr : 0 < r) :
    Submodule ℂ C(↥K,L2 ι) where
  carrier := {s | ∃ (f : E × W ι → ℂ) (hf : RegularOn K r f), slices hr hf = s}
  zero_mem' := ⟨0,_,slices_zero K ι hr⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,hf.add hg,slices_add hr hf hg⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,rfl⟩
    exact ⟨c • f,_,slices_smul hr c hf⟩

abbrev A (K : Set E) (ι : Type) [Fintype ι] (hr : 0 < r) := ↥(extendible K ι hr)

def ofAnalytic (hr : 0 < r) (hf : RegularOn K r f) : A K ι hr :=
  ⟨slices hr hf,f,hf,rfl⟩

theorem ofAnalytic_zero (K : Set E) (ι : Type) [Fintype ι] (hr : 0 < r) :
    ofAnalytic (K := K) (ι := ι) hr (f := 0) (fun _ _ ↦ analyticAt_const) = 0 :=
  Subtype.ext (slices_zero K ι hr)

theorem ofAnalytic_add (hr : 0 < r) (hf : RegularOn K r f) (hg : RegularOn K r g) :
    ofAnalytic hr (hf.add hg) = ofAnalytic hr hf + ofAnalytic hr hg :=
  Subtype.ext (slices_add hr hf hg)

theorem ofAnalytic_smul (hr : 0 < r) (c : ℂ) (hf : RegularOn K r f) :
    ofAnalytic hr (f := c • f) (fun x hx ↦ analyticAt_const.smul (hf x hx)) = c • ofAnalytic hr hf :=
  Subtype.ext (slices_smul hr c hf)

theorem induction {hr : 0 < r} {p : A K ι hr → Prop}
    (a : A K ι hr) (h : ∀ (f : E × W ι → ℂ) (hf : RegularOn K r f), p (ofAnalytic hr hf)) :
    p a := by
  obtain ⟨f,hf,e⟩ := a.property
  exact (show ofAnalytic hr hf = a from Subtype.ext e) ▸ h f hf

end ANNS.ChapterIII.Hardy
