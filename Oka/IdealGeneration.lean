module

public import Oka.OpenGeneration
public import Oka.ChartVanishing

/-! Turn a common finite family of vanishing functions into generators of the actual
kernel sheaf using sectionwise local combinations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.AnalyticSheaf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]


open SiteSections

variable (D : Opens X) (Z : Set D)

theorem ambient_mem (p : D) : (p : X) ∈ ambientSubset D Z ↔ p ∈ Z := by
  exact Subtype.val_injective.mem_set_image

theorem exists_vanishing_family [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]
    (hclosed : IsClosed Z) (hZ : LocallyAnalytic (E := E) D Z) (p : D) :
    Nonempty (VanishingFamily E (ambientSubset D Z) (p : X)) := by
  by_cases hp : p ∈ Z
  · obtain ⟨V, hV, hpV, hVD, n, f, hf, he⟩ := hZ p hp
    apply vanishing_in_chart _ _ f (fun i => holNear_of_open hV (hf i) hpV)
    filter_upwards [hV.mem_nhds hpV] with z hz
    exact (ambient_mem D Z ⟨z, hVD hz⟩).trans (he ⟨z,hVD hz⟩ hz)
  · have hU : IsOpen (ambientSubset D Zᶜ) :=
      D.isOpen.isOpenMap_subtypeVal _ hclosed.isOpen_compl
    apply vanishing_in_chart _ _ (fun _ : Fin 1 => fun _ => 1)
      (fun _ => Eventually.of_forall (fun _ => contMDiffAt_const))
    filter_upwards [hU.mem_nhds ⟨p, hp, rfl⟩] with z hz
    obtain ⟨r, hr, rfl⟩ := hz
    rw [ambient_mem]
    simp [show r ∉ Z from hr]

variable {p : X} (A : VanishingFamily E (ambientSubset D Z) p)

def vanishingOpen : Opens D :=
  ⟨Subtype.val ⁻¹' A.domain, A.isOpen.preimage continuous_subtypeVal⟩

theorem vanishingSection_exists (i : Fin A.count) :
    ∃ s : IdealSection (E := E) D Z (vanishingOpen D Z A),
      ∀ r : vanishingOpen D Z A, sectionValue r (idealInclusion (E := E) D Z (vanishingOpen D Z A) s) = A.g i r.val := by
  let U := vanishingOpen D Z A
  let t : Section (E := E) D univ U := sectionOfNear D U (A.g i) (by
    rintro x ⟨r, hr, rfl⟩
    exact A.hol i r.val hr)
  have ht : toSubset D Z U t = 0 := by
    apply (restriction_eq_zero_iff D Z U t).mpr
    intro r hZ
    exact A.vanishes i r.val r.property ⟨r.val,hZ,rfl⟩
  obtain ⟨s,hs⟩ := exists_idealSection D Z U t ht
  refine ⟨s, fun r => ?_⟩
  rw [hs]
  rfl

def vanishingSection (i : Fin A.count) :
    IdealSection (E := E) D Z (vanishingOpen D Z A) :=
  (vanishingSection_exists D Z A i).choose

theorem ideal_local_span
    (W : Over (vanishingOpen D Z A)) (t : IdealSection (E := E) D Z W.left)
    (q : D) (hq : q ∈ W.left) :
    ∃ (T : Over (vanishingOpen D Z A)) (j : T ⟶ W), q ∈ T.left ∧
      res (idealSheaf D Z) j.left t ∈
        Submodule.span ((structureSheaf (E := E) D).obj.obj (op T.left))
          (Set.range (fun i => res (idealSheaf D Z) T.hom (vanishingSection D Z A i))) := by
  let f := functionOfSection D W.left (idealInclusion D Z W.left t)
  have hf : HolNear E f q.val := holNear_section D W.left _ q.val ⟨q,hq,rfl⟩
  have hz : ∀ᶠ z in 𝓝 q.val, z ∈ ambientSubset D Z → f z = 0 := by
    filter_upwards [(ambientOpen D W.left).isOpen.mem_nhds ⟨q,hq,rfl⟩] with z hzw hzm
    obtain ⟨r, hr, rfl⟩ := hzw
    have hrZ := (ambient_mem D Z r).mp hzm
    exact (functionOfSection_at D W.left (idealInclusion D Z W.left t) ⟨r,hr⟩).trans
      ((restriction_eq_zero_iff D Z W.left _).mp (idealInclusion_vanishes D Z W.left t) ⟨r,hr⟩ hrZ)
  obtain ⟨c, hc, he⟩ := A.generate q.val (W.hom.le hq) f hf hz
  have hca : ∀ᶠ z in 𝓝 q.val, ∀ i, HolNear E (c i) z :=
    Filter.eventually_all.mpr (fun i => (hc i).eventually_nhds)
  obtain ⟨B, hsub, hB, hqB⟩ := mem_nhds_iff.mp (hca.and he)
  let Topen : Opens D := W.left ⊓ ⟨Subtype.val ⁻¹' B, hB.preimage continuous_subtypeVal⟩
  let T : Over (vanishingOpen D Z A) := Over.mk
    (homOfLE (show Topen ≤ vanishingOpen D Z A from inf_le_left.trans W.hom.le))
  let j : T ⟶ W := Over.homMk (homOfLE inf_le_left)
  let a (i : Fin A.count) : Section (E := E) D univ T.left := sectionOfNear D T.left (c i) (by
    rintro z ⟨r, hr, rfl⟩
    exact (hsub hr.2).1 i)
  refine ⟨T, j, ⟨hq, hqB⟩, ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨a, ?_⟩
  apply kernelInclusion_injective (restrictionMorphism D Z) T.left
  change idealInclusion D Z T.left _ = idealInclusion D Z T.left _
  rw [map_sum]
  apply section_ext_value
  intro r
  rw [map_sum]
  have hm (i : Fin A.count) :
      sectionValue r (idealInclusion D Z T.left
        (a i • res (idealSheaf D Z) T.hom (vanishingSection D Z A i))) =
        c i r.val * A.g i r.val := by
    rw [map_smul]
    erw [idealInclusion_res D Z T.hom.le]
    exact congrArg (c i r.val * ·)
      ((vanishingSection_exists D Z A i).choose_spec ⟨r.val, T.hom.le r.property⟩)
  simp only [hm]
  erw [idealInclusion_res D Z j.left.le]
  exact ((hsub r.property.2).2).symm.trans
    (functionOfSection_value D W.left (idealInclusion D Z W.left t) ⟨r.val,r.property.1⟩)

def vanishingGenerators : ((idealSheaf (E := E) D Z).over (vanishingOpen D Z A)).GeneratingSections :=
  generatingSections_over_of_locally_span (idealSheaf D Z) (vanishingOpen D Z A)
    (vanishingSection D Z A) (ideal_local_span D Z A)

instance vanishingGenerators_finite : (vanishingGenerators D Z A).IsFiniteType where
  finite := inferInstanceAs (Finite (Fin A.count))

theorem ideal_isFiniteType [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    (hclosed : IsClosed Z) (hZ : LocallyAnalytic (E := E) D Z) :
    (idealSheaf (E := E) D Z).IsFiniteType := by
  apply isFiniteType_of_generators
  intro q
  obtain ⟨A⟩ := exists_vanishing_family D Z hclosed hZ q
  exact ⟨vanishingOpen D Z A, A.mem, vanishingGenerators D Z A, inferInstance⟩

end Oka.AnalyticSheaf
