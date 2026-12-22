module

public import ANNSUedaBridge.LimitDifferential

/-! # ANNS IV.1.27–28. A representative calculation of exactness on the limit. -/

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

namespace Differential

/-- A description of the cohomology by representatives, eventual
coboundaries and the locally convex final topology. -/
structure Realization {B A : Sequence} (D : Differential B A) (G : Type)
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] where
  q : ∀ i,A.E i →ₗ[ℂ] G
  compat : ∀ i j (l : i ≤ j) x,q j (A.move i j l x) = q i x
  onto : ∀ z,∃ i x,q i x = z
  exact_iff : ∀ i x,q i x = 0 ↔ ∃ j,∃ l : i ≤ j,∃ b,D.d j b = A.move i j l x
  continuous : ∀ i,Continuous (q i)
  final : ∀ {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
      [PolynormableSpace ℂ F] (f : G →ₗ[ℂ] F),
      (∀ i,Continuous (f.comp (q i))) → Continuous f

namespace Realization
variable {B A : Sequence} {D : Differential B A} {G : Type}
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    (P : D.Realization G)

def project : A.Limit →ₗ[ℂ] G := A.descend P.q P.compat

theorem project_apply (i : ℕ) (x : A.E i) :
    P.project (A.leg i x) = P.q i x := A.descend_apply P.q P.compat i x

theorem surjective : Surjective P.project := by
  intro z
  obtain ⟨i,x,rfl⟩ := P.onto z
  exact ⟨_,P.project_apply i x⟩

theorem kills (i : ℕ) (b : B.E i) : P.q i (D.d i b) = 0 :=
  (P.exact_iff i _).mpr ⟨i,le_rfl,b,(A.same _ _).symm⟩

theorem ker_project : P.project.ker = D.boundaries := by
  apply Submodule.ext
  intro z
  constructor
  · obtain ⟨i,x,rfl⟩ := A.represents z
    intro hx
    obtain ⟨j,l,b,hb⟩ := (P.exact_iff i x).mp ((P.project_apply i x).symm.trans hx)
    refine ⟨B.leg j b,?_⟩
    change D.onLimit (B.leg j b) = _
    rw [D.onLimit_apply,hb,A.leg_move]
  rintro ⟨y,rfl⟩
  obtain ⟨i,b,rfl⟩ := B.represents y
  change P.project (D.onLimit (B.leg i b)) = 0
  rw [D.onLimit_apply,P.project_apply,P.kills]

end Realization
end Differential

end
end ANNS.ChapterIV.JetTopology
