module

public import ANNSUedaBridge.Ueda81LocalMaps

/-! # ANNS IV.8.1. Choosing holomorphic representatives for arbitrary local linear lifts. -/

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
variable {D : FlatData C J} {F : D.DefiningMap n}
    {V W T : Opens C} {U : I → Opens C}


variable [T2Space X]

/-- Restriction of the local map to the frame selected by the patch. -/
def TraceLift (L : LiftOn F V) {p : C} (u : Patch F.toJet p) : Prop :=
  ∃ h : Conormal.centerOpen C u.V u.op ≤ V,
    ∀ q : Conormal.centerOpen C u.V u.op,
      (L.app h (D.localFrame u.j (fun _ hx => u.sub hx))).val q =
        Ideal.Quotient.mk _ (Main.scalarPointGerm u.V u.op u.f u.hol q.val q.property)

theorem trace_exists (hs : Smooth C) (hc : IsCompact C) (L : LiftOn F V) (p : V) :
    ∃ u : Patch F.toJet p.val, TraceLift L u := by
  obtain ⟨i,hi⟩ := D.line.covers_patches D.cover p.val
  let W := V ⊓ D.line.patches C i
  let a : D.extension.group W := D.localFrame i inf_le_right
  let t := jetValue (L.app (W := W) inf_le_left a)
  obtain ⟨r⟩ := t.exists_nearRepresentative ⟨p.val,p.property,hi⟩
  have hrep (x : X) (hx : x ∈ C ∩ r.domain) :
      Ideal.Quotient.mk (ideal C x ^ (n+1+1))
        (Main.scalarPointGerm _ r.isOpen _ r.holomorphic x hx.2) =
      (F.toJet.image.part i).val ⟨⟨x,hx.1⟩,(r.trace_subset x hx).2⟩ := by
    let q : W := ⟨⟨x,hx.1⟩,r.trace_subset x hx⟩
    exact (congrArg (lower q.val (n+1)) (r.represents x hx)).trans
      ((L.reduces_value inf_le_left a q).trans (F.val.local_value i inf_le_right q))
  have hgen := F.toJet.generates p.val hs hc i hi _
    (hrep p.val.val ⟨p.val.property,r.point_mem⟩)
  obtain ⟨Y,hy,hp,sub,he⟩ := zero_near hs hc p.val _ r.isOpen r.point_mem
    r.func r.holomorphic hgen
  let Z := Y ∩ D.V i
  have hz : IsOpen Z := hy.inter (D.line.isOpen i)
  have rz : Z ⊆ r.domain := inter_subset_left.trans sub
  have h := r.holomorphic.mono rz
  have rep (x : X) (hx : x ∈ C ∩ Z) :
      Ideal.Quotient.mk (ideal C x ^ (n+1+1)) (Main.scalarPointGerm Z hz r.func h x hx.2) =
        (F.toJet.image.part i).val ⟨⟨x,hx.1⟩,hx.2.2⟩ :=
    hrep x ⟨hx.1,rz hx.2⟩
  have zero (x : X) (hx : x ∈ Z) : r.func x = 0 ↔ x ∈ C := by
    refine ⟨he x hx.1,fun hxC => ?_⟩
    have gen := F.toJet.generates ⟨x,hxC⟩ hs hc i hx.2 _ (rep x ⟨hxC,hx⟩)
    have mem : Main.scalarPointGerm Z hz r.func h x hx ∈ ideal C x := by
      rw [← gen]
      exact Ideal.subset_span (mem_singleton _)
    exact vanish_at ⟨x,hxC⟩ mem
  let z : Patch F.toJet p.val :=
    ⟨i,Z,hz,⟨hp,hi⟩,inter_subset_right,r.func,h,zero,rep⟩
  have l : Conormal.centerOpen C Z hz ≤ W :=
    fun q hq => r.trace_subset q.val ⟨q.property,rz hq⟩
  refine ⟨z,l.trans inf_le_left,?_⟩
  intro q
  exact (L.localFrame_value l inf_le_left i inf_le_right q).trans
    (r.represents q.val ⟨q.val.property,rz q.property⟩).symm

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
