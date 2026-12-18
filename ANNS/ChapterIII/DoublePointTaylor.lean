module

public import ANNS.ChapterIII.DualTaylor

/-! # ANNS III.2.31(ii). First order Taylor data on the ANNS stalk -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

open Oka TrivSqZeroExt
open scoped DualNumber

abbrev centered : LocalRing line.object (0:ℂ) ≃+* HolGerm ℂ :=
  EuclideanGerm.equivalence (A := line) (fun _ ↦ line_good)

def taylor : LocalRing line.object (0:ℂ) →+* DualNumber ℂ := jet.comp centered.toRingHom

theorem taylor_apply (hp : 0 ∈ D) (s : line.Ring D) (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (he : ∀ z : D, s.val z = f z.val) :
    taylor (line.object.space.presheaf.germ D (0:ℂ) hp s) =
      (⟨f 0,deriv f 0⟩ : DualNumber ℂ) := by
  change jetFun (centered _) = _
  rw [show centered (line.object.space.presheaf.germ D (0:ℂ) hp s) = HolGerm.ofFun f hf from
    EuclideanGerm.equivalence_germ (A := line) (fun _ ↦ line_good) hp s f hf he,jetFun_ofFun]

theorem taylor_coord : taylor coordGerm = ε := by
  unfold coordGerm
  rw [taylor_apply trivial (variableZ ⊤) id analyticAt_id (fun _ ↦ rfl),deriv_id]
  rfl

theorem taylor_const (c : ℂ) :
    taylor (line.object.space.presheaf.germ ⊤ (0:ℂ) trivial (line.object.scalar c)) =
      (⟨c,0⟩ : DualNumber ℂ) := by
  rw [taylor_apply trivial _ (fun _ ↦ c) analyticAt_const (fun _ ↦ rfl),deriv_const]

theorem taylor_surjective : Function.Surjective taylor := by
  rintro ⟨a,b⟩
  let c := fun x : ℂ ↦ line.object.space.presheaf.germ ⊤ (0:ℂ) trivial (line.object.scalar x)
  refine ⟨c a + c b * coordGerm,?_⟩
  unfold c
  rw [map_add,map_mul,taylor_coord,taylor_const,taylor_const]
  apply TrivSqZeroExt.ext
  · change a + b * 0 = a
    simp
  · change 0 + (b * 1 + 0 * 0) = b
    simp

theorem taylor_fst (s : LocalRing line.object (0:ℂ)) :
    (taylor s).fst = line.object.germValue (0:ℂ) s := by
  obtain ⟨D,h,t,rfl⟩ := line.object.space.presheaf.exists_germ_eq s
  let a : line.Ring D := t
  exact (congrArg TrivSqZeroExt.fst (taylor_apply h a (Atlas.extend a)
    (line_good.mp (extend_good a h)) (fun z ↦ (extend_eq a z).symm))).trans
    ((EuclideanGerm.extend_at a h).trans (Atlas.value a ⟨0,h⟩).symm)

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
