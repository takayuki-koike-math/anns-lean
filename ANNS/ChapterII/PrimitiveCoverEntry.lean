module

public import ANNS.ChapterII.ScalarSignComparison
public import ANNS.ChapterII.LogFormGluing
public import ANNS.ChapterII.PrimitivePartition

/-! # ANNS II.3.83–84. Allow distinct locally constant values on different components of an intersection. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.Cover

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat
open BundleConnection.Primal
open scoped ContDiff Manifold Topology
attribute [local instance] OrderedCech.has_ext
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M)
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

open LocalDeRham ScalarDescent OrderedCech.Parallel
attribute [local instance] ANNS.ChapterII.sections_additive

theorem local_entry (W : Opens M) (f : (locallyConstant M ℂ).group W) (x : W) :
    (((iso E (M := M)).hom.hom.app (op W) f : sectionGroup c₀ hc₀ A₀ W)).val.val x.val
      (fun i : Fin 0 ↦ i.elim0) 0 = f.val x := by
  obtain ⟨V,hx,i,he⟩ := local_scalar ((constantSections W).symm f) x
  let a : (locallyConstant M ℂ).group V := (GX M ℂ).obj.map (homOfLE i).op f
  let b : sectionGroup c₀ hc₀ A₀ W := (iso E (M := M)).hom.hom.app (op W) f
  have e : ((iso E (M := M)).hom.hom.app (op V) a : sectionGroup c₀ hc₀ A₀ V) =
      restriction c₀ hc₀ A₀ i b :=
    ConcreteCategory.congr_hom ((iso E (M := M)).hom.hom.naturality (homOfLE i).op) f
  have h : Open.restriction A₀ V W i b.val = constantForm c₀ hc₀ A₀ ht₀ V (fun _ ↦ f.val x) :=
    (congrArg Subtype.val e.symm).trans (constant_value c₀ hc₀ A₀ ht₀ V a (f.val x) he)
  let u : Fin 0 → TangentSpace 𝓘(ℝ,E) x.val := fun k ↦ k.elim0
  have h' := congrArg (fun w ↦ w.val x.val u 0) h
  rw [Open.restriction_apply A₀ V W i _ hx,constantForm_apply _ _ _ _ _ _ hx] at h'
  exact h'

def cycle (m : ℕ) (z : A (GX M ℂ) U m) (hz : d (GX M ℂ) U m z = 0) : Z c₀ hc₀ A₀ U m := by
  let a := (bundleCochains c₀ hc₀ A₀ U m).symm (cm U (iso E (M := M)).hom m z)
  refine ⟨a,?_⟩
  change parallelCoboundary c₀ hc₀ A₀ U m a = 0
  apply (bundleCochains c₀ hc₀ A₀ U (m+1)).injective
  rw [bundleCochains_d,show bundleCochains c₀ hc₀ A₀ U m a = _ from
    (bundleCochains c₀ hc₀ A₀ U m).apply_symm_apply _,d_cm,hz,map_zero,map_zero]

theorem cycle_value (m : ℕ) (z : A (GX M ℂ) U m) (hz : d (GX M ℂ) U m z = 0)
    (t : Fin (m+1) → κ) (x : OrderedCech.meet U t) :
    ((cycle E U m z hz).val.val t).val x.val (fun i : Fin 0 ↦ i.elim0) 0 = (z t).val x :=
  local_entry E (OrderedCech.meet U t) (z t) x

end ANNS.ChapterII.Primitive.Cover
