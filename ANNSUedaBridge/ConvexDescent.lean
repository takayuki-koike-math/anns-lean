module

public import ANNSUedaBridge.ConvexSequence

/-! # ANNS IV.1.27–28. Universal property without a Hausdorff quotient. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

namespace Sequence
variable (A : Sequence) {G : Type} [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    [PolynormableSpace ℂ G]

theorem final (f : A.Limit →ₗ[ℂ] G) :
    Continuous f ↔ ∀ i,Continuous (f.comp (A.leg i)) :=
  final_iff A.leg f

variable (f : ∀ i,A.E i →ₗ[ℂ] G)
    (hf : ∀ i,Continuous (f i))
    (compat : ∀ i j (l : i ≤ j) x,f j (A.move i j l x) = f i x)

def descend : A.Limit →ₗ[ℂ] G :=
  Module.DirectLimit.lift ℂ ℕ A.E A.maps f compat

omit [TopologicalSpace G] [PolynormableSpace ℂ G] in
theorem descend_apply (i : ℕ) (x : A.E i) : A.descend f compat (A.leg i x) = f i x :=
  Module.DirectLimit.lift_of (f:=A.maps) f compat x

include hf in
theorem continuous_descend : Continuous (A.descend f compat) := by
  apply (A.final _).mpr
  intro i
  rw [show (A.descend f compat).comp (A.leg i) = f i from
    LinearMap.ext (A.descend_apply f compat i)]
  exact hf i

omit [TopologicalSpace G] [PolynormableSpace ℂ G] in
theorem unique {f g : A.Limit →ₗ[ℂ] G} (h : ∀ i x,f (A.leg i x) = g (A.leg i x)) :
    f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨i,x,rfl⟩ := A.represents z
  exact h i x

end Sequence

end
end ANNS.ChapterIV.JetTopology
