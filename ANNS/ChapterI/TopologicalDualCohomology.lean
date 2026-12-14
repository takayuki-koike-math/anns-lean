module

public import ANNS.ChapterI.FrechetClosedRange
public import ANNS.ChapterI.StrongDualTopology
public import ANNS.ChapterI.StrongQuotientDual
public import ANNS.ChapterI.StrictLFOpenMapping

/-! # ANNS I.6.52(i–ii): duality of topological cohomology

Both cohomologies are the actual kernel/image quotients, with the
quotient/subspace topologies. Hahn–Banach proves surjectivity without
Frechet hypotheses. Openness onto the image proves injectivity; the
Frechet and strict LF open mapping theorems supply that condition.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.TopologicalCohomology

variable {A B C : Type*}
variable [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
variable [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
variable [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
variable (f : A →L[ℂ] B) (g : B →L[ℂ] C) (hfg : g.comp f = 0)

/-- The original boundary map with its codomain restricted to cycles. -/
def boundary : A →L[ℂ] g.ker := f.codRestrict g.ker (fun x ↦ by
  change g (f x) = 0
  exact congrArg (fun t : A →L[ℂ] C ↦ t x) hfg)

/-- Cohomology with its actual quotient topology, possibly non-Hausdorff. -/
abbrev Cohomology := g.ker ⧸ (boundary f g hfg).range

abbrev dualCycles : Submodule ℂ (StrongDual ℂ B) := (ContinuousLinearMap.precomp ℂ f).ker

local instance : AddCommGroup (dualCycles f) := (dualCycles f).addCommGroup
local instance : Module ℂ (dualCycles f) := (dualCycles f).module

/-- Transposed boundaries as continuous maps into transposed cycles. -/
def dualBoundary : StrongDual ℂ C →L[ℂ] dualCycles f :=
  (ContinuousLinearMap.precomp ℂ g).codRestrict _ (fun l ↦ by
    ext x
    change l (g (f x)) = 0
    rw [show g (f x) = 0 from congrArg (fun t : A →L[ℂ] C ↦ t x) hfg, map_zero])

/-- The cohomology of the strong-dual complex, with the actual quotient topology. -/
abbrev DualCohomology := dualCycles f ⧸ (dualBoundary f g hfg).range

/-- A continuous dual cocycle descends continuously to the original cohomology. -/
def pairing : dualCycles f →ₗ[ℂ] StrongDual ℂ (Cohomology f g hfg) where
  toFun l := (boundary f g hfg).range.liftQL (l.val.comp g.ker.subtypeL) (by
    rintro _ ⟨a, rfl⟩
    exact congrArg (fun t : StrongDual ℂ A ↦ t a) l.property)
  map_add' l k := by
    ext x
    obtain ⟨x, rfl⟩ := (boundary f g hfg).range.mkQ_surjective x
    rfl
  map_smul' c l := by
    ext x
    obtain ⟨x, rfl⟩ := (boundary f g hfg).range.mkQ_surjective x
    rfl

omit [IsTopologicalAddGroup B] in
theorem dualBoundary_le_ker_pairing : (dualBoundary f g hfg).range ≤ (pairing f g hfg).ker := by
  rintro _ ⟨l, rfl⟩
  ext x
  obtain ⟨x, rfl⟩ := (boundary f g hfg).range.mkQ_surjective x
  change l (g x.val) = 0
  rw [show g x.val = 0 from x.property, map_zero]

/-- The natural comparison map of I.6.52. Continuity is addressed separately. -/
def iota : DualCohomology f g hfg →ₗ[ℂ] StrongDual ℂ (Cohomology f g hfg) :=
  (dualBoundary f g hfg).range.liftQ (pairing f g hfg) (dualBoundary_le_ker_pairing f g hfg)

omit [IsTopologicalAddGroup B] in
@[simp] theorem iota_mk_mk (l : dualCycles f) (x : g.ker) :
    iota f g hfg (Submodule.Quotient.mk l) (Submodule.Quotient.mk x) = l.val x.val := rfl

omit [IsTopologicalAddGroup B] in
/-- I.6.52(i), in the stronger form noted in I.6.53: only Hahn–Banach is needed. -/
theorem iota_surjective [PolynormableSpace ℂ B] : Surjective (iota f g hfg) := by
  intro l
  let ql := l.comp (boundary f g hfg).range.mkQL
  obtain ⟨u, hu⟩ := StrongDual.exists_extension g.ker ql
  have hu_cycle : u ∈ dualCycles f := by
    ext a
    have h := hu (boundary f g hfg a)
    change u (f a) = _ at h
    rw [show ql (boundary f g hfg a) = 0 from by
      change l ((boundary f g hfg).range.mkQ (boundary f g hfg a)) = 0
      rw [show (boundary f g hfg).range.mkQ (boundary f g hfg a) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩, map_zero]] at h
    exact h
  refine ⟨Submodule.Quotient.mk ⟨u, hu_cycle⟩, ?_⟩
  ext x
  obtain ⟨x, rfl⟩ := (boundary f g hfg).range.mkQ_surjective x
  exact hu x

/-- I.6.52(ii): openness onto the relative image suffices for injectivity. -/
theorem iota_injective_of_open [PolynormableSpace ℂ C] (ho : IsOpenMap g.rangeRestrict) :
    Injective (iota f g hfg) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨u, rfl⟩ := (dualBoundary f g hfg).range.mkQ_surjective z
  have hu : u.val ∈ DualPair.weakAnnihilator g.ker := by
    intro x hx
    exact congrArg (fun l : StrongDual ℂ (Cohomology f g hfg) ↦
      l (Submodule.Quotient.mk (⟨x, hx⟩ : g.ker))) hz
  rw [← ANNS.Frechet.transpose_range_eq_annihilator_of_open g ho] at hu
  obtain ⟨l, hl⟩ := hu
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨l, Subtype.ext hl⟩

theorem iota_bijective_of_open [PolynormableSpace ℂ B] [PolynormableSpace ℂ C]
    (ho : IsOpenMap g.rangeRestrict) : Bijective (iota f g hfg) :=
  ⟨iota_injective_of_open f g hfg ho, iota_surjective f g hfg⟩

variable [ContinuousSMul ℂ B]

/-- Restriction to cycles lands in the annihilator of boundaries. -/
def restrictCycles : dualCycles f →L[ℂ] QuotientDual.annihilator (boundary f g hfg).range :=
  ((ContinuousLinearMap.precomp ℂ g.ker.subtypeL).comp (dualCycles f).subtypeL).codRestrict _
    (fun l ↦ by
      ext x
      obtain ⟨a, ha⟩ := x.property
      change l.val x.val.val = 0
      rw [← ha]
      exact congrArg (fun t : StrongDual ℂ A ↦ t a) l.property)

/-- I.6.52(iii): continuity follows from bounded lifts on the Hausdorff quotient. -/
theorem iota_continuous (hlift : QuotientDual.BoundedLifts (boundary f g hfg).range) :
    Continuous (iota f g hfg) := by
  apply (dualBoundary f g hfg).range.isQuotientMap_mkQ.continuous_iff.mpr
  exact ((QuotientDual.descendCLM (boundary f g hfg).range hlift).comp
    (restrictCycles f g hfg)).continuous

/-- The natural comparison, bundled with the proven strong continuity. -/
def iotaCLM (hlift : QuotientDual.BoundedLifts (boundary f g hfg).range) :
    DualCohomology f g hfg →L[ℂ] StrongDual ℂ (Cohomology f g hfg) :=
  ⟨iota f g hfg, iota_continuous f g hfg hlift⟩

end ANNS.TopologicalCohomology
