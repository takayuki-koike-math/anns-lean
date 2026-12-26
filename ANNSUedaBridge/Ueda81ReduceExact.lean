module

public import ANNSUedaBridge.Ueda81ReduceExtension

/-! # ANNS IV.8.1. The reduction has the right kernel and is locally onto. -/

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

/-- Its kernel consists exactly of the sections all of whose coefficients
are in the ideal of the center. -/
theorem red_kernel (a : D.extension.group V) :
    e.redSection a = 0 ↔
      ∀ (p : V) (i : J) (hi : p.val ∈ D.line.patches C i),
        (a.val p).val ⟨i,hi⟩ ∈ ideal C p.val.val := by
  constructor
  · intro he p i hi
    let j := Power.index B p.val
    have h : Ideal.Quotient.mk (ideal C p.val.val ^ (0+1))
        ((a.val p).val ⟨ι j.val,e.sub j.val j.property⟩) = 0 :=
      congrArg (fun f : (Power.conormalPower B 0).group V => f.val p j) he
    have hz : (a.val p).val ⟨ι j.val,e.sub j.val j.property⟩ ∈ ideal C p.val.val := by
      simpa only [zero_add,pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp h
    rw [(a.val p).property (ι j.val) i (e.sub j.val j.property) hi]
    exact Ideal.mul_mem_right _ _ hz
  intro he
  apply Subtype.ext
  funext p i
  change Ideal.Quotient.mk (ideal C p.val.val ^ (0+1))
    ((a.val p).val ⟨ι i.val,e.sub i.val i.property⟩) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  simpa only [zero_add,pow_one] using he p (ι i.val) (e.sub i.val i.property)

/-- A reduced section has an ambient lift near every point. The proof
chooses one frame and lifts one holomorphic coefficient locally. -/
theorem red_surjective (v : (Power.conormalPower B 0).group V) (p : V) :
    ∃ (U : Opens C) (_ : p.val ∈ U) (uv : U ≤ V) (a : D.extension.group U),
      e.redSection a = (Power.conormalPower B 0).resHom (homOfLE uv) v := by
  obtain ⟨i,hi⟩ := B.normalExtension.covers_patches B.covers p.val
  let W := V ⊓ B.W i
  let z : S W 0 := ⟨fun q => v.val ⟨q.val,q.property.1⟩ ⟨i,q.property.2⟩,v.property.2 i⟩
  obtain ⟨U,hp,l,A,ha⟩ := z.property ⟨p.val,p.property,hi⟩
  let uv : U ≤ V := l.le.trans inf_le_left
  let ui : U ≤ B.W i := l.le.trans inf_le_right
  let h : U ≤ D.line.patches C (ι i) := fun _ hx => e.sub i (ui hx)
  let b : ambient U := ⟨ambientValue A,
    TopCat.PrelocalPredicate.sheafifyOf (P := ambientPre C) ⟨A,rfl⟩⟩
  let a := D.scale b (D.localFrame (ι i) h)
  refine ⟨U,hp,uv,a,?_⟩
  apply Subtype.ext
  funext q j
  let v' := (Power.conormalPower B 0).resHom (homOfLE uv) v
  have hv : (e.redSection a).val q ⟨i,ui q.property⟩ = v'.val q ⟨i,ui q.property⟩ := by
    rw [e.red_value]
    change Ideal.Quotient.mk _ (b.val q * (D.frameAt (ι i) q.val (h q.property)).val
      ⟨ι i,h q.property⟩) = _
    rw [D.frame_self,mul_one]
    exact congrFun ha q
  exact (((e.redSection a).property.1 q i j.val (ui q.property) j.property).trans
    (congrArg (Power.change B 0 i j.val q.val * ·) hv)).trans
      (v'.property.1 q i j.val (ui q.property) j.property).symm

end Represents

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
