module

public import ANNSUedaBridge.ObstructionDegree

/-! # ANNS IV.6.9. The unit sheaf of the n-th thickening. -/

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
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
namespace FormalCoefficient
variable {U V : Opens C} {m n : ℕ}

abbrev JetUnit (p : C) (n : ℕ) := Additive (R p n)ˣ

def JetRegular (n : ℕ) {U : Opens C} (a : ∀ p : U,JetUnit p.val n) :=
  (jets C n).pred (fun p => (a p).toMul.val) ∧
  (jets C n).pred (fun p => (a p).toMul.inv)

def jetUnits (C : Set X) (n : ℕ) : Coeff (fun p : C => JetUnit p n) where
  pred := JetRegular n
  res i _ h := ⟨(jets C n).res i _ h.1,(jets C n).res i _ h.2⟩
  locality f h := by
    constructor
    · apply (jets C n).locality
      intro p
      obtain ⟨W,hp,j,hj⟩ := h p
      exact ⟨W,hp,j,hj.1⟩
    · apply (jets C n).locality
      intro p
      obtain ⟨W,hp,j,hj⟩ := h p
      exact ⟨W,hp,j,hj.2⟩
  zero_mem U := ⟨(1 : S U n).property,(1 : S U n).property⟩
  add_mem ha hb := ⟨local_mul C n ha.1 hb.1,local_mul C n hb.2 ha.2⟩
  neg_mem ha := ⟨ha.2,ha.1⟩

def toUnit (a : (jetUnits C n).group U) : (S U n)ˣ :=
  Units.mkOfMulEqOne ⟨fun p => (a.val p).toMul.val,a.property.1⟩
    ⟨fun p => (a.val p).toMul.inv,a.property.2⟩
    (Subtype.ext (funext (fun p => (a.val p).toMul.val_inv)))

def ofUnit (a : (S U n)ˣ) : (jetUnits C n).group U :=
  ⟨fun p => Additive.ofMul (Units.map (evaluation C n U p).toMonoidHom a),
    a.val.property,a.inv.property⟩

def equivalence (U : Opens C) (n : ℕ) : (jetUnits C n).group U ≃+ Additive (S U n)ˣ where
  toFun a := Additive.ofMul (toUnit a)
  invFun a := ofUnit a.toMul
  left_inv _ := Subtype.ext (funext (fun _ => Additive.toMul.injective (Units.ext rfl)))
  right_inv _ := Additive.toMul.injective (Units.ext rfl)
  map_add' _ _ := Additive.toMul.injective (Units.ext rfl)

end FormalCoefficient

end
end ANNS.ChapterIV.SmoothCurve
