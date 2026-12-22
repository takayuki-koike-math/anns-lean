module

public import ANNSUeda.PreparedExtension

/-! # ANNS IV.8.13. Recovering scalar defining functions with precisely the given first jet. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


namespace Prepared

variable {J K : Type} [T2Space X] [Fintype J]
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)) {Ω : Set X}

variable (E : ExtensionData P)

def start : System P.Z J (⋃ i,E.V i) where
  ambient_isOpen := isOpen_iUnion E.ho
  domain := E.V
  isOpen := E.ho
  subordinate i := subset_iUnion _ i
  covers := E.covers
  coord := P.scalarDefiningCover.coord
  holomorphic i := (P.scalarDefiningCover.holomorphic i).mono (E.sub i)
  zero_iff i x hx := P.scalarDefiningCover.zero_iff _ _ (E.sub i hx)
  generates i x hx := P.scalarDefiningCover.generates _ x ⟨hx.1,E.sub i hx.2⟩
  transition i j x := E.T i j x 0 0
  locally_constant i j := (E.locally_constant i j).comp (fun t => t 0 0)
  unit_norm i j x hx := by
    obtain ⟨p,he⟩ := E.range i j x hx
    rw [← he,← P.hTunit]
    exact Main.unitary_scalar_norm_one _
  cocycle i j k x hx := by
    have h := congrArg (fun t : Matrix (Fin 1) (Fin 1) ℂ => t 0 0) (E.cocycle i j k x hx)
    simpa only [Matrix.mul_apply,Fin.sum_univ_one] using h

theorem start_order : (start P E).Order 1 := by
  intro i j x hx
  let p : StalkOverlapPoints P.Z P.V i j := ⟨x,hx.1,E.sub i hx.2.1,E.sub j hx.2.2⟩
  change scalar x (E.T i j x 0 0) * P.initialScalarGerm j x p.property.2.2 -
    P.initialScalarGerm i x p.property.2.1 ∈ ideal P.Z x ^ 2
  rw [E.agrees i j p hx.2]
  simpa only [neg_sub] using (ideal P.Z x ^ 2).neg_mem (P.initialScalar_firstOrder i j p)

end Prepared

end
end ANNS.ChapterIV.SmoothCurve
