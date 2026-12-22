module

public import ANNS.ChapterIII.NormalizationRegular

/-! # ANNS III.2.167. Weak sections as locally bounded holomorphic sections on the regular locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set Filter
open Coherence
open Oka.Grauert.Normalize
open scoped Topology
variable {R T : LocRingSpC} {x : R.space} {U V : Opens R.space}

/-- The original ANNS open set U ∩ Xreg. -/
abbrev window (R : LocRingSpC) (U : Opens R.space) : Opens R.space :=
  U ⊓ ⟨Reduction.regular R, Reduction.regular_open R⟩

/-- The bound is required near every point of U, including singular points. -/
def LocallyBounded (s : Sections R.space (window R U)) : Prop :=
  ∀ x ∈ U, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ window R U,
    ‖R.value (U := window R U) ⟨y,hy⟩ s‖ ≤ C

variable (h : IsComplexSpace R) (r : Reduced R)

abbrev point (x : window R U) : domain h r U :=
  ⟨x.val,x.property.1,of_smooth h r x.property.2⟩

def value (t : Sec (sheaf h r) U) (x : window R U) :=
  (show sections h r U from t).val (point h r x)

def Represents (t : Sec (sheaf h r) U) (s : Sections R.space (window R U)) : Prop :=
  ∀ x : window R U, value h r t x = R.value x s

theorem ext {s t : Sec (sheaf h r) U} (e : ∀ x, value h r s x = value h r t x) : s = t := by
  change (show sections h r U from s) = (show sections h r U from t)
  apply Subtype.ext
  funext z
  exact e ⟨z.val,z.property.1,to_smooth h r z.property.2⟩

theorem restrict_value (i : V ≤ U) (t : Sec (sheaf h r) U) (x : window R V) :
    value h r (Oka.Transfer.rst (sheaf h r) i t) x =
      value h r t ⟨x.val,i x.property.1,x.property.2⟩ := rfl

theorem bounded {t : Sec (sheaf h r) U} {s : Sections R.space (window R U)}
    (e : Represents h r t s) : LocallyBounded s := by
  obtain ⟨f,hf,k⟩ := (show sections h r U from t).property
  intro x hx
  obtain ⟨C,_,a⟩ := hf x hx
  refine ⟨C,?_⟩
  filter_upwards [a] with y hy l
  rw [← e ⟨y,l⟩,value,k]
  exact (hy (of_smooth h r l.2)).2

theorem regular_section (t : Sec (sheaf h r) U) :
    ∃! s : Sections R.space (window R U), LocallyBounded s ∧ Represents h r t s := by
  obtain ⟨f,hf,k⟩ := (show sections h r U from t).property
  obtain ⟨s,e⟩ := glue (A := modelFunctions h r) (U := window R U) (f := f)
    (fun x hx ↦ (hf x hx.1).hol (of_smooth h r hx.2))
  have a : Represents h r t s := fun x ↦ (k (point h r x)).trans (e x).symm
  exact ⟨s,⟨bounded h r a,a⟩,fun v b ↦ (modelFunctions h r).ext
    (fun x ↦ (b.2 x).symm.trans (a x))⟩

theorem section_iff (s : Sections R.space (window R U)) :
    LocallyBounded s ↔ ∃! t : Sec (sheaf h r) U, Represents h r t s := by
  refine ⟨?_,fun ⟨_,a,_⟩ ↦ bounded h r a⟩
  intro a
  let f : R.space → ℂ := fun y ↦
    if hy : y ∈ window R U then R.value (U := window R U) ⟨y,hy⟩ s else 0
  have e (y : window R U) : R.value y s = f y.val := by simp only [f,dite_eq_left y.property]
  have b (x : R.space) (hx : x ∈ U) : Weak (modelFunctions h r) x f := by
    obtain ⟨C,hC⟩ := a x hx
    apply weak_iff.mpr
    refine ⟨C,eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [U.isOpen.mem_nhds hx,hC] with y hy l k
    have j : y ∈ window R U := ⟨hy,to_smooth h r k⟩
    exact ⟨⟨window R U,j,s,e⟩,(e ⟨y,j⟩) ▸ l j⟩
  let t : sections h r U := ⟨fun x ↦ f x.val,f,b,fun _ ↦ rfl⟩
  exact ⟨t,fun x ↦ (e x).symm,fun v z ↦ ext h r (fun x ↦ (z x).trans (e x))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

