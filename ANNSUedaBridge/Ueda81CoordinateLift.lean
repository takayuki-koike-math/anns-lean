module

public import ANNSUedaBridge.Ueda81LocalMaps

/-! # ANNS IV.8.1. Local sheaf lifts supplied by holomorphic representatives. -/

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


namespace Represents

variable [T2Space X] (e : Represents F.toJet B ι)

def chartImage (i : K) (h : W ≤ B.W i) : (idealJets C (n+1)).group W := by
  let t : S W (n+1+1) :=
    restriction C (n+1+1) (homOfLE h) (B.coordinateSection i (n+1+1))
  refine ⟨t.val,t.property,?_⟩
  intro p
  change Ideal.Quotient.mk (ideal C p.val.val ^ (0+1)) (germ B.toCover i p.val (h p.property)) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  simpa only [zero_add,pow_one] using germ_mem B.toCover i p.val ⟨p.val.property,h p.property⟩

def onChart (i : K) (h : W ≤ B.W i) :
    D.extension.group W →+ (idealJets C (n+1)).group W where
  toFun a := jetScale (D.component a (ι i) (fun _ hx => e.sub i (h hx))) (chartImage i h)
  map_zero' := by
    apply Subtype.ext
    funext p
    change Ideal.Quotient.mk (ideal C p.val.val ^ (n+1+1+1)) 0 * _ = 0
    rw [map_zero,zero_mul]
  map_add' a b := by
    apply Subtype.ext
    funext p
    let j := (⟨ι i,e.sub i (h p.property)⟩ : {j // p.val ∈ D.line.patches C j})
    change Ideal.Quotient.mk (ideal C p.val.val ^ (n+1+1+1))
      ((a.val p).val j + (b.val p).val j) * _ = _
    exact (congrArg (· * (chartImage i h).val p)
      (map_add (Ideal.Quotient.mk (ideal C p.val.val ^ (n+1+1+1)))
        ((a.val p).val j) ((b.val p).val j))).trans (add_mul _ _ _)

theorem onChart_value (i : K) (h : W ≤ B.W i) (a : D.extension.group W) (p : W) :
    (e.onChart i h a).val p =
      Ideal.Quotient.mk _ ((a.val p).val ⟨ι i,e.sub i (h p.property)⟩) *
        Ideal.Quotient.mk _ (germ B.toCover i p.val (h p.property)) := rfl

/-- The holomorphic equation defines a local lift of φ, with no compatibility
condition imposed at the next order. -/
def chartLift (e : Represents F.toJet B ι) (i : K) : LiftOn F (B.W i) where
  app h := e.onChart i h
  natural _ _ _ := rfl
  linear h b a := by
    apply Subtype.ext
    funext p
    rw [e.onChart_value]
    change Ideal.Quotient.mk _ (b.val p * (a.val p).val ⟨ι i,e.sub i (h p.property)⟩) * _ = _
    rw [map_mul,mul_assoc]
    rfl
  lifts h a := by
    apply Subtype.ext
    funext p
    rw [cutJet_value,e.onChart_value,map_mul,pointTruncate_mk,pointTruncate_mk,
      F.val.apply_value a p (ι i) (e.sub i (h p.property)),e.value i p.val (h p.property)]
    rfl

end Represents

theorem local_lifts [T2Space X] (hs : Smooth C) (hc : IsCompact C)
    (F : D.DefiningMap n) :
    ∃ (I : Type) (U : I → Opens C), iSup U = ⊤ ∧ Nonempty (∀ i,LiftOn F (U i)) := by
  obtain ⟨_,B,ι,e⟩ := exists_representation hs hc F.toJet
  exact ⟨_,B.W,(homCycle (empty hs hc) e.order).total,⟨e.chartLift⟩⟩

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
