module

public import ANNSUedaBridge.OrderMap

/-! # ANNS IV.8.3. Isomorphism of the two abelian sheaves on the center. -/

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
namespace System
variable {J : Type} {Ω : Set X} {m n : ℕ} (A : System C J Ω)
namespace Power

variable [T2Space X] (h : interior C = ∅) (ha : A.Order 1)

include h ha
theorem bijective (n : ℕ) (V : Opens C) :
    Bijective ((conormalPower A n).applyHom (degree C n) (toLayer A n)
      (toLayer_section A h ha n) V) := by
  constructor
  · intro a b e
    apply Subtype.ext
    funext p i
    have he : toLayer A n p.val (a.val p) = toLayer A n p.val (b.val p) :=
      congrArg (fun z : (degree C n).group V => z.val p) e
    rw [toLayer_at A h ha _ _ (a.property.1 p) i.val i.property,
      toLayer_at A h ha _ _ (b.property.1 p) i.val i.property] at he
    exact mult_injective A p.val i.val i.property h n he
  intro b
  obtain ⟨hb,hz⟩ := (degree_test b.val).mp b.property
  choose f hf using fun p : V => fun i : {i // p.val ∈ A.W i} =>
    mult_surj A p.val i.val i.property (b.val p) (hz p)
  have ht : (conormalPower A n).pred (U := V) f := by
    constructor
    · intro p i j hi hj
      apply mult_injective A p.val j hj h n
      rw [mult_change A p.val i hi h ha j hj]
      exact (hf p ⟨j,hj⟩).trans (hf p ⟨i,hi⟩).symm
    intro i
    let g : S V (n+1) := ⟨b.val,hb⟩
    exact local_division A h i inf_le_right (restriction C _ (homOfLE inf_le_left) g)
      _ (fun p => hf ⟨p.val,p.property.1⟩ ⟨i,p.property.2⟩)
  exact ⟨⟨f,ht⟩,Subtype.ext (funext (fun p => hf p (index A p.val)))⟩

/-- I^(n+1)/I^(n+2) ≅ N^(-(n+1)) on the center, as abelian sheaves. -/
def sheafIso (n : ℕ) : (conormalPower A n).sheaf ≅ (degree C n).sheaf := by
  let f := (conormalPower A n).map (degree C n) (toLayer A n) (toLayer_section A h ha n)
  have : ∀ V,IsIso (f.hom.app V) := fun V =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective A h ha n V.unop)
  have : IsIso f.hom := NatIso.isIso_of_isIso_app _
  exact ObjectProperty.isoMk _ (asIso f.hom)

end Power
end System

end
end ANNS.ChapterIV.SmoothCurve
