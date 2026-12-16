module

public import Oka.FirstCoherence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The full ideal of vanishing sections is the kernel of restriction to the subset.
Restriction is locally surjective by the description of sections via representatives. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Oka.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

def toSubset (D : Opens X) (Z : Set D) (U : Opens D) :
    Section (E := E) D univ U →+* Section (E := E) D Z U where
  toFun s := ⟨fun p _ => s.val p ⟨mem_univ _⟩, by
    intro p
    obtain ⟨V, hpV, i, A, hA⟩ := s.property p
    refine ⟨V, hpV, i, A, ?_⟩
    funext q hq
    exact congrFun (congrFun hA q) ⟨mem_univ _⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def ambientSubset (D : Opens X) (Z : Set D) : Set X := Subtype.val '' Z

instance sectionModule (D : Opens X) (Z : Set D) (U : Opens D) :
    Module (Section (E := E) D univ U) (Section (E := E) D Z U) :=
  Module.compHom _ (toSubset (E := E) D Z U)

def moduleRestriction (D : Opens X) (Z : Set D) {U V : Opens D} (i : U ⟶ V) :
    Section (E := E) D Z V →ₛₗ[restriction (E := E) D univ i] Section (E := E) D Z U where
  toFun := restriction D Z i
  map_add' := (restriction D Z i).map_add
  map_smul' _ _ := rfl

def modulePresheaf (D : Opens X) (Z : Set D) :
    PresheafOfModules (structureSheaf (E := E) D).obj where
  obj U := ModuleCat.of (Section (E := E) D univ U.unop) (Section (E := E) D Z U.unop)
  map {U V} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (((structureSheaf (E := E) D).obj).map i).hom).obj
      (ModuleCat.of (Section (E := E) D univ V.unop) (Section (E := E) D Z V.unop)))
    { toFun := moduleRestriction D Z i.unop
      map_add' := (moduleRestriction D Z i.unop).map_add
      map_smul' := (moduleRestriction D Z i.unop).map_smul' }
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

def moduleSheaf (D : Opens X) (Z : Set D) :
    SheafOfModules (structureSheaf (E := E) D) where
  val := modulePresheaf D Z
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)
      (X := TopCat.of D) (modulePresheaf (E := E) D Z).presheaf).mpr
    exact (typeSheaf (E := E) D Z).property

def restrictionLinear (D : Opens X) (Z : Set D) (U : Opens D) :
    Section (E := E) D univ U →ₗ[Section (E := E) D univ U] Section (E := E) D Z U where
  toFun := toSubset D Z U
  map_add' := (toSubset D Z U).map_add
  map_smul' _ _ := (toSubset D Z U).map_mul _ _

def restrictionMorphism (D : Opens X) (Z : Set D) :
    SheafOfModules.unit (structureSheaf (E := E) D) ⟶ moduleSheaf (E := E) D Z where
  val := {
    app := fun U => ModuleCat.ofHom
      (X := (SheafOfModules.unit (structureSheaf (E := E) D)).val.obj U)
      (Y := (moduleSheaf (E := E) D Z).val.obj U)
      (restrictionLinear D Z U.unop)
    naturality := fun _ => by ext; rfl }

abbrev additiveRestriction (D : Opens X) (Z : Set D) :=
  (SheafOfModules.toSheaf (structureSheaf (E := E) D)).map (restrictionMorphism D Z)

theorem restriction_locallySurjective (D : Opens X) (Z : Set D) :
    TopCat.Presheaf.IsLocallySurjective (additiveRestriction (E := E) D Z).hom := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t p hp
  obtain ⟨V, hpV, i, A, hA⟩ := t.property ⟨p, hp⟩
  refine ⟨V, i.le, ⟨ofRepresentative univ A, ?_⟩, hpV⟩
  exact Subtype.ext hA

instance additiveRestriction_epi (D : Opens X) (Z : Set D) :
    Epi (additiveRestriction (E := E) D Z) :=
  (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp (restriction_locallySurjective D Z)

instance restrictionMorphism_epi (D : Opens X) (Z : Set D) :
    Epi (restrictionMorphism (E := E) D Z) :=
  (SheafOfModules.toSheaf (structureSheaf (E := E) D)).epi_of_epi_map inferInstance

/-- The full vanishing ideal sheaf, as the categorical kernel of the
actual restriction morphism. Its sectionwise description is proved below. -/
def idealSheaf (D : Opens X) (Z : Set D) : SheafOfModules (structureSheaf (E := E) D) :=
  kernel (restrictionMorphism D Z)

def restrictionComplex (D : Opens X) (Z : Set D) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of D)) :=
  (ShortComplex.mk (kernel.ι (restrictionMorphism (E := E) D Z))
    (restrictionMorphism D Z) (kernel.condition _)).map
      (SheafOfModules.toSheaf (structureSheaf D))

theorem restrictionComplex_shortExact (D : Opens X) (Z : Set D) :
    (restrictionComplex (E := E) D Z).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply ShortComplex.exact_of_f_is_kernel
    exact KernelFork.mapIsLimit _ (kernelIsKernel (restrictionMorphism D Z))
      (SheafOfModules.toSheaf (structureSheaf D))
  · dsimp [restrictionComplex]
    infer_instance
  · change Epi (additiveRestriction (E := E) D Z)
    infer_instance

theorem restriction_eq_zero_iff (D : Opens X) (Z : Set D) (U : Opens D)
    (s : Section (E := E) D univ U) :
    toSubset D Z U s = 0 ↔ ∀ p : U, ∀ _hp : p.val ∈ Z, s.val p ⟨mem_univ _⟩ = 0 := by
  constructor
  · intro h p hp
    exact congrFun (congrFun (congrArg Subtype.val h) p) ⟨hp⟩
  · intro h
    apply Subtype.ext
    funext p hp
    exact h p hp.down

abbrev IdealSection (D : Opens X) (Z : Set D) (U : Opens D) :=
  (idealSheaf (E := E) D Z).val.obj (op U)

def idealInclusion (D : Opens X) (Z : Set D) (U : Opens D) :
    IdealSection (E := E) D Z U →ₗ[Section (E := E) D univ U] Section (E := E) D univ U :=
  ((kernel.ι (restrictionMorphism (E := E) D Z)).val.app (op U)).hom

theorem idealInclusion_vanishes (D : Opens X) (Z : Set D) (U : Opens D)
    (s : IdealSection (E := E) D Z U) : toSubset D Z U (idealInclusion D Z U s) = 0 := by
  have h := congrArg (fun f : idealSheaf (E := E) D Z ⟶ moduleSheaf D Z =>
    f.val.app (op U) s) (kernel.condition (restrictionMorphism D Z))
  exact h

theorem exists_idealSection (D : Opens X) (Z : Set D) (U : Opens D)
    (s : Section (E := E) D univ U) (hs : toSubset D Z U s = 0) :
    ∃ t : IdealSection (E := E) D Z U, idealInclusion D Z U t = s := by
  exact SiteSections.exists_kernelSection (restrictionMorphism (E := E) D Z) U s hs

theorem idealInclusion_res (D : Opens X) (Z : Set D) {U V : Opens D} (h : V ≤ U)
    (s : IdealSection (E := E) D Z U) :
    idealInclusion D Z V ((idealSheaf (E := E) D Z).val.map (homOfLE h).op s) =
      restriction D univ (homOfLE h) (idealInclusion D Z U s) := by
  have hh := congrArg (fun f => f s)
    ((kernel.ι (restrictionMorphism (E := E) D Z)).val.naturality (homOfLE h).op)
  exact hh

/-- A local description by finitely many holomorphic equations at points of the subset.
Relative closedness is a separate hypothesis. -/
def LocallyAnalytic (D : Opens X) (Z : Set D) : Prop :=
  ∀ p ∈ Z, ∃ (V : Set X) (_hV : IsOpen V), (p : X) ∈ V ∧ V ⊆ D ∧
    ∃ (n : ℕ) (f : Fin n → X → ℂ),
      (∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (f i) V) ∧
      ∀ q : D, (q : X) ∈ V → (q ∈ Z ↔ ∀ i, f i q = 0)

end
end Oka.AnalyticSheaf
