module

public import ANNS.ChapterIII.OkaEuclideanModel
public import ANNS.ChapterIII.OkaReducedOpen
public import Oka.NormalizeMap

/-! # Realizing a reduced Euclidean patch as an ANNS chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set Filter ComplexTangent
open Oka Oka.Grauert Oka.Grauert.Normalize
open scoped Topology
variable {n : ℕ} {V : Opens (H n)} {R T : LocRingSpC}

open Oka.Grauert.AnalyticSpace

variable {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
  {A : Stein.Functions B} {D : Stein.Functions C} {u : B → H n} {v : C → H n}

theorem represent (p : Stein.Presentation A u) (x : B) (f : B → ℂ) :
    Hol A x f ↔ ∃ g : H n → ℂ, AnalyticAt ℂ g (u x) ∧ f =ᶠ[𝓝 x] g ∘ u := by
  let : Nonempty B := ⟨x⟩
  obtain ⟨j,k⟩ := Function.injective_iff_hasLeftInverse.mp p.embedding.injective
  exact (param_of_presentation p k x).represent f

def transition (p : Stein.Presentation A u) (q : Stein.Presentation D v)
    (e : B ≃ₜ C) (a : ∀ x, v (e x) = u x) : Grauert.Map A D (SteinFactor.hom e) := by
  apply ofHol
  intro x f h
  obtain ⟨g,hg,k⟩ := (represent q (e x) f).mp h
  apply (represent p x _).mpr
  refine ⟨g,(a x) ▸ hg,?_⟩
  filter_upwards [(e.continuous.continuousAt (x := x)).eventually k] with y hy
  exact hy.trans (congrArg g (a y))

theorem red_identity (h : IsComplexSpace R) (r : Reduced R) :
    IsIso (redMap (reduced h r)) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  exact reduced_identity (ReducedFunctions.atlas h r) R.scalar (reduced h r).presented

variable {X : AnalyticSpace}

def toDomain (u : X → H n) (p : Stein.Presentation X.A u) (k : IsOpenMap u)
    [IsIso (redMap X)] : object X ≅ model (⟨range u,k.isOpen_range⟩ : Opens (H n)) := by
  let W : Opens (H n) := ⟨range u,k.isOpen_range⟩
  let e : X ≃ₜ W := p.embedding.toHomeomorph
  let q := euclidean_presentation W
  let f := fromModel (euclidean W) (euclidean_reduced W) X.atlas
    (transition p q e (fun _ ↦ rfl))
  let g := transition q p e.symm (fun w ↦ congrArg Subtype.val (e.apply_symm_apply w))
  have := red_identity (euclidean W) (euclidean_reduced W)
  have a : IsIso (redMap X.reduction) := by
    rw [show redMap X.reduction = 𝟙 X.reduction from reduced_ext fun _ ↦ rfl]
    infer_instance
  have b : IsIso f := iso_base (f := f) g e.symm_apply_apply e.apply_symm_apply
  exact functor.mapIso ((asIso (redMap X)).symm ≪≫ asIso f)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

