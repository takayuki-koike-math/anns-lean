module

public import ANNSUedaBridge.Ueda81AtlasFrames

/-! # ANNS IV.8.1. Reducing the source in the flat frames of an arbitrary realization. -/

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
variable {U V W : Opens C} {D : FlatData C J} {s : D.DefiningJet n}

namespace Represents

variable [T2Space X] (e : Represents s B ι)

include e in
/-- The component of an ambient germ, reduced in the chosen frame. -/
def redAt (p : C) : D.Fiber p →+ Power.Fiber B p where
  toFun a i := Ideal.Quotient.mk _ (a.val ⟨ι i.val,e.sub i.val i.property⟩)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem red_matches (p : C) (a : D.Fiber p) :
    Power.Matches B 0 p (e.redAt p a) := by
  intro i j hi hj
  let q := Ideal.Quotient.mk (ideal C p.val ^ (0+1))
  change q (a.val ⟨ι j,e.sub j hj⟩) =
    q (scalar p.val (B.transition i j p.val)) ^ 1 * q (a.val ⟨ι i,e.sub i hi⟩)
  rw [a.property (ι i) (ι j) (e.sub i hi) (e.sub j hj),map_mul,
    D.coefficient,e.transition i j p.val ⟨hi,hj⟩,
    pow_one (q (scalar p.val (D.line.g (ι i) (ι j) p.val))),mul_comm]

theorem red_regular (a : D.extension.group V) :
    (Power.conormalPower B 0).pred (U := V) (fun p => e.redAt p.val (a.val p)) := by
  refine ⟨fun p => e.red_matches p.val (a.val p),?_⟩
  intro i
  let W := V ⊓ B.W i
  let b : D.extension.group W := D.extension.resHom (homOfLE inf_le_left) a
  let z := D.component b (ι i) (fun _ hx => e.sub i hx.2)
  exact (scalarJet z 0).property

include e in
/-- j⁻¹E to E|C in the same flat frames as the holomorphic equations.
The target is the public frame presentation of the first conormal power. -/
def reduce : D.extension.sheaf ⟶ (Power.conormalPower B 0).sheaf :=
  D.extension.map (Power.conormalPower B 0) e.redAt
    (fun {U} {f} hf => e.red_regular (V := U) ⟨f,hf⟩)

include e in
def redSection (a : D.extension.group V) : (Power.conormalPower B 0).group V :=
  e.reduce.hom.app (op V) a

theorem red_value (a : D.extension.group V) (p : V) (i : K) (hi : p.val ∈ B.W i) :
    (e.redSection a).val p ⟨i,hi⟩ =
      Ideal.Quotient.mk _ ((a.val p).val ⟨ι i,e.sub i hi⟩) := rfl

end Represents

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
