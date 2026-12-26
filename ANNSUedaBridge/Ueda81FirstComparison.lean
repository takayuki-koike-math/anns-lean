module

public import ANNSUedaBridge.Ueda81ReduceExact

/-! # ANNS IV.8.1. The prescribed comparison on the reduced line is an isomorphism. -/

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

omit [T2Space X] in
theorem first_value (i : K) (p : C) (hi : p ∈ B.W i) :
    Ideal.Quotient.mk (ideal C p.val ^ 2) (germ B.toCover i p.val hi) =
      (D.first.part (ι i)).val ⟨p,e.sub i hi⟩ := by
  have h := congrArg (fun v : D.line.JetSection C 1 =>
    (v.part (ι i)).val ⟨p,e.sub i hi⟩) s.first_eq
  exact (congrArg (pointTruncate (E := ℂ × ℂ) C (Nat.succ_pos n) p)
    (e.value i p hi)).trans h

/-- (E restricted to the reduced curve) ≅ I/I² in any chart system
representing the prescribed morphism. -/
def firstIso (h : interior C = ∅) :
    (Power.conormalPower B 0).sheaf ≅ (idealJets C 0).sheaf :=
  Power.sheafIso B h (e.order.mono (Nat.succ_pos n)) 0

theorem first_factor (h : interior C = ∅) :
    e.reduce ≫ (e.firstIso h).hom = D.firstMorphism.hom := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro a
  let U : Opens C := V.unop
  let b : D.extension.group U := a
  let r := e.redSection b
  apply Subtype.ext
  funext p
  change Power.toLayer B 0 p.val (r.val p) = (D.firstMorphism.apply b).val p
  let i := Power.index B p.val
  rw [Power.toLayer_at B h (e.order.mono (Nat.succ_pos n)) p.val _ (r.property.1 p)
    i.val i.property,D.firstMorphism.apply_value b p (ι i.val) (e.sub _ i.property),
    firstMorphism_images,← e.first_value i.val p.val i.property]
  change Power.mult B p.val i.val i.property 0
    (Ideal.Quotient.mk _ ((b.val p).val ⟨ι i.val,e.sub _ i.property⟩)) = _
  rw [Power.mult_mk,pow_one (germ B.toCover i.val p.val i.property),map_mul,mul_comm]

theorem first_unique (h : interior C = ∅)
    (v : (Power.conormalPower B 0).sheaf ⟶ (idealJets C 0).sheaf)
    (hv : e.reduce ≫ v = D.firstMorphism.hom) :
    v = (e.firstIso h).hom := by
  rw [← e.first_factor h] at hv
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  let b : (Power.conormalPower B 0).group U.unop := a
  apply Subtype.ext
  funext p
  obtain ⟨W,hp,i,t,ht⟩ := e.red_surjective b p
  have eq : v.hom.app (op W) (e.redSection t) =
      (e.firstIso h).hom.hom.app (op W) (e.redSection t) :=
    congrArg (fun F : D.extension.sheaf ⟶ (idealJets C 0).sheaf => F.hom.app (op W) t) hv
  rw [ht] at eq
  have val (F : (Power.conormalPower B 0).sheaf ⟶ (idealJets C 0).sheaf) :
      F.hom.app (op W) ((Power.conormalPower B 0).resHom (homOfLE i) b) =
        (idealJets C 0).resHom (homOfLE i) (F.hom.app U a) :=
    ConcreteCategory.congr_hom (F.hom.naturality (homOfLE i).op) b
  rw [val v,val (e.firstIso h).hom] at eq
  exact congrArg (fun g : (idealJets C 0).group W => g.val ⟨p.val,hp⟩) eq

theorem unique_comparison (h : interior C = ∅) :
    ∃! u : (Power.conormalPower B 0).sheaf ≅ (idealJets C 0).sheaf,
      e.reduce ≫ u.hom = D.firstMorphism.hom :=
  ⟨e.firstIso h,e.first_factor h,fun v hv => Iso.ext (e.first_unique h v.hom hv)⟩

end Represents

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
