module

public import ANNS.ChapterIII.SmoothScalarPartial

/-! # ANNS III.2.203. Reduction of the potential condition to one type of primitive -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open ANNS.ChapterII.LocalDeRham
open scoped Bundle ContDiff Manifold Topology
attribute [local instance] has_ext

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {U T W : Opens X}
open ScalarForms ScalarForms.Smooth ANNS.ChapterIII.Bidegree Bidegree.WithFrame
open scoped ContDiff TensorProduct
open Filter Set
variable {x : X} {f g : X → ℂ}

abbrev cut (i : T ≤ U) : Sections A U p q →ₗ[ℂ] Sections A T p q :=
  (line A).restrictForm p q i

theorem cut_cut (i : T ≤ U) (j : U ≤ W) (v : Sections A W p q) :
    cut i (cut j v) = cut (i.trans j) v := rfl

theorem cut_anti (i : T ≤ U) (v : Sections A U p q) :
    cut i (anti v) = anti (cut i v) := rfl

theorem cut_hol (i : T ≤ U) (v : Sections A U p q) :
    cut i (hol v) = hol (cut i v) := rfl

theorem cut_hessian (i : T ≤ U) (v : Sections A U p q) :
    cut i (hessian v) = hessian (cut i v) := rfl

theorem anti_twice (v : Sections A U p q) : anti (anti v) = 0 :=
  (line A).dbar_square v

abbrev Potential (A : Atlas X) : Prop :=
  ∀ w : Sections A ⊤ 1 1, Exact w → ∃ f : Sections A ⊤ 0 0, w = hessian f

abbrev ClosedPrimitive (A : Atlas X) : Prop :=
  ∀ v : Sections A ⊤ 0 1, anti v = 0 → ∃ f : Sections A ⊤ 0 0, hol v = hessian f

theorem potential_iff (A : Atlas X) : Potential A ↔ ClosedPrimitive A := by
  constructor
  · intro h v hv
    exact h (hol v) ((exact_iff _).mpr ⟨0,v,map_zero _,hv,by rw [map_zero]; exact (zero_add _).symm⟩)
  intro h w hw
  obtain ⟨u,v,hu,hv,rfl⟩ := (exact_iff w).mp hw
  obtain ⟨g,hg⟩ := h (bar u) (by rw [anti_bar,hu,map_zero])
  obtain ⟨f,hf⟩ := h v hv
  have e := congrArg (fun t : Sections A ⊤ 1 1 => Smooth.bar t) hg
  rw [hol_bar,involution,hessian_bar] at e
  refine ⟨f - bar g,?_⟩
  rw [map_sub,hf,e,sub_eq_add_neg]; exact add_comm _ _

end ANNS.ChapterIII.Kazama.Potentials

