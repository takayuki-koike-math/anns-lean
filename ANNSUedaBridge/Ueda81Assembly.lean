module

public import ANNSUedaBridge.Ueda81FlatCover

/-! # ANNS IV.8.1. Glue the lift on a refinement into the prescribed quotient sheaf. -/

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

namespace FlatData.Over

variable {D : FlatData C J} [T2Space X] (d : Over D B ι)

/-- Honest sections of O / I^(m+1). The frame law is inherited from D. -/
def assemble (d : Over D B ι) (hb : B.Order m) : D.line.JetSection C m := by
  let data (i : J) (p : D.line.patches C i) :=
    d.entry m i p.val p.property (pick B p.val) (picked B p.val)
  have reg (i : J) : (localPredicate (E := ℂ × ℂ) C m).pred (data i) := by
    apply Infinitesimal.of_local (U := D.line.patches C i)
    intro p
    let k := pick B p.val
    have ho := (D.line.isOpen i).inter (B.isOpen k)
    have hs : D.V i ∩ B.domain k ⊆ D.V i ∩ D.V (ι k) :=
      inter_subset_inter Subset.rfl (d.sub k)
    have hf := ((D.line.hol i (ι k)).mono hs).mul ((B.holomorphic k).mono inter_subset_right)
    refine ⟨_,ho,_,hf,?_⟩
    have hcont : Continuous (fun q : D.line.patches C i => (q.val : X)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    filter_upwards [hcont.continuousAt.eventually (ho.mem_nhds
      (show (p.val : X) ∈ _ from ⟨p.property,picked B p.val⟩))] with q hq
    exact ⟨hq,d.consistent hb i q.val q.property k (pick B q.val) hq.2 (picked B q.val)⟩
  refine ⟨fun i => ⟨data i,reg i⟩,?_⟩
  intro i j p hi hj
  change data i ⟨p,hi⟩ = _ * data j ⟨p,hj⟩
  unfold data entry
  rw [← map_mul,← mul_assoc,D.line.coefficient_law i j (ι (pick B p)) p.val
    ⟨⟨hi,hj⟩,d.sub _ (picked B p)⟩]

theorem assemble_val (hb : B.Order m) (i : J) (p : C) (hi : p ∈ D.line.patches C i)
    (k : K) (hk : p.val ∈ B.domain k) :
    ((d.assemble hb).part i).val ⟨p,hi⟩ = d.entry m i p hi k hk :=
  d.consistent hb i p hi _ k (picked B p) hk

theorem assemble_self (hb : B.Order m) (k : K) (p : C) (hk : p.val ∈ B.domain k) :
    ((d.assemble hb).part (ι k)).val ⟨p,d.sub k hk⟩ =
      Ideal.Quotient.mk _ (germ B.toCover k p.val hk) := by
  rw [d.assemble_val hb _ _ _ k hk,entry,D.coefficient,D.line.diagonal _ _ (d.sub k hk)]
  have e : scalar p.val 1 = 1 := by
    apply Subtype.ext
    rfl
  rw [e,one_mul]

end FlatData.Over

end System

end
end ANNS.ChapterIV.SmoothCurve
