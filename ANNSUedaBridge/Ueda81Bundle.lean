module

public import ANNSUedaBridge.Ueda81Ambient

/-! # ANNS IV.8.1. The restricted flat extension as a sheaf of sections. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

namespace FlatData

open CategoryTheory.Limits Opposite
variable {U V W : Opens C} (D : FlatData C J)

/-- A germ of the line E, recorded in all frames at p. The convention
is eᵢ = Tᵢⱼ eⱼ, so the coefficients of a section satisfy aⱼ = aᵢ Tᵢⱼ. -/
def fiber (p : C) : AddSubgroup ({i : J // p ∈ D.line.patches C i} → Stalk p.val) where
  carrier := {f | ∀ i j hi hj, f ⟨j,hj⟩ = f ⟨i,hi⟩ * D.line.coefficient i j p.val ⟨hi,hj⟩}
  zero_mem' := fun _ _ _ _ => (zero_mul _).symm
  add_mem' {x y} hx hy := by
    intro i j hi hj
    exact ((congrArg₂ (· + ·) (hx i j hi hj) (hy i j hi hj))).trans (add_mul _ _ _).symm
  neg_mem' {x} hx := fun i j hi hj =>
    (congrArg Neg.neg (hx i j hi hj)).trans (neg_mul _ _).symm

abbrev Fiber (p : C) := ↥(D.fiber p)

instance fiberGroup (p : C) : AddCommGroup (D.Fiber p) :=
  inferInstance

def FieldRegular (a : (p : V) → D.Fiber p.val) : Prop :=
  ∀ (U : Opens C) (uv : U ≤ V) (i : J) (ui : U ≤ D.line.patches C i),
    (scalars C).pred (U := U) (fun p => (a ⟨p.val,uv p.property⟩).val ⟨i,ui p.property⟩)

/-- The extension restricted to the center, with ambient germs as scalars. -/
def extension : Coeff D.Fiber where
  pred := D.FieldRegular
  res := by
    intro V W i a ha U h j hj
    exact ha U (h.trans i.le) j hj
  locality := by
    intro V a ha U h i hi
    apply (scalars C).locality
    intro p
    obtain ⟨W,hp,k,hw⟩ := ha ⟨p.val,h p.property⟩
    exact ⟨U ⊓ W,⟨p.property,hp⟩,homOfLE inf_le_left,
      hw (U ⊓ W) inf_le_right i (inf_le_left.trans hi)⟩
  zero_mem _ := fun U _ _ _ => (scalars C).zero_mem U
  add_mem := by
    intro V a b ha hb U h i hi
    exact (scalars C).add_mem (ha U h i hi) (hb U h i hi)
  neg_mem := by
    intro V a ha U h i hi
    exact (scalars C).neg_mem (ha U h i hi)

def transitionGerm (i j : J) (hi : U ≤ D.line.patches C i)
    (hj : U ≤ D.line.patches C j) : ambient U := by
  refine ⟨fun p => D.line.coefficient i j p.val ⟨hi p.property,hj p.property⟩,?_⟩
  change (ambientPre C).sheafify.pred (U := U) (fun p =>
    D.line.coefficient i j p.val ⟨hi p.property,hj p.property⟩)
  apply TopCat.PrelocalPredicate.sheafifyOf (P := ambientPre C)
  exact ⟨⟨_,(D.line.isOpen i).inter (D.line.isOpen j),fun p =>
    ⟨hi p.property,hj p.property⟩,D.line.g i j,D.line.hol i j⟩,rfl⟩

def frameAt (i : J) (p : C) (hi : p ∈ D.line.patches C i) : D.Fiber p :=
  ⟨fun j => D.line.coefficient i j.val p.val ⟨hi,j.property⟩,
    fun j k hj hk => (D.line.coefficient_law i j k p.val ⟨⟨hi,hj⟩,hk⟩).symm⟩

def frame (i : J) : D.extension.group (D.line.patches C i) :=
  ⟨fun p => D.frameAt i p.val p.property,fun _ hi j hj => (D.transitionGerm i j hi hj).property⟩

theorem frame_self (i : J) (p : C) (hi : p ∈ D.line.patches C i) :
    (D.frameAt i p hi).val ⟨i,hi⟩ = 1 := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({p.val} : Set X), D.line.g i i y = 1
  rw [nhdsSet_singleton]
  filter_upwards [(D.line.isOpen i).mem_nhds hi] with y hy
  exact D.line.diagonal i y hy

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
