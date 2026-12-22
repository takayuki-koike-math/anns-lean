module

public import ANNSUedaBridge.LayerDivision

/-! # ANNS IV.6.13. The powers of the conormal ideal have coherent associated graded pieces. -/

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


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer
namespace Center.Layer
set_option maxHeartbeats 240000
set_option Elab.async false
variable {J : Type} {Ω : Set X} {U V W : Opens C} {n : ℕ} {p : C}


open Opposite Oka.Grauert
attribute [local instance] module

variable (A : Cover C J Ω) (i : J)

def basis (h : interior C = ∅) (n : ℕ) :
    LocalFrame.Basis (A := functions C) (sheaf C n) (patch A i) where
  sectionVal := generator A i n
  free j r e := free A i j h n r e
  spans {U} j a p hp := by
    obtain ⟨W,ho,hp',_,b,hb,e⟩ := local_factor A i j n a ⟨p,hp⟩
    let V : Opens C := U ⊓ ⟨Subtype.val ⁻¹' W,ho.preimage continuous_subtypeVal⟩
    let k : V ≤ U := inf_le_left
    let t : Representative (E := ℂ × ℂ) C V := ⟨W,ho,fun q => q.property.2,b,hb⟩
    let r := representativeSection t 0
    refine ⟨V,k,⟨hp,hp'⟩,r,?_⟩
    change (r • (degree C n).resHom (homOfLE (k.trans j)) (generator A i n) : H V n) =
      (degree C n).resHom (homOfLE k) a
    apply Subtype.ext
    funext q
    exact (frame_product A i (k.trans j) n r q
      (Main.scalarPointGerm W ho b hb q.val.val q.property.2) rfl).trans
        (e ⟨q.val,k q.property⟩ q.property.2)

include A in
theorem coherent [T2Space X] (h : interior C = ∅) (hc : IsCompact C) (n : ℕ) :
    Oka.AnalyticSheaf.Coherent (functions C).R (sheaf C n) := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let _ : SecondCountableTopology C := second_countable hc
  apply Oka.Grauert.coherent_of_windows (atlas A hc).coherent
  intro q
  obtain ⟨j,hj⟩ := mem_iUnion.mp (A.covers q.property)
  exact ⟨patch A j,hj,⟨(basis A j h n).window⟩⟩

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
