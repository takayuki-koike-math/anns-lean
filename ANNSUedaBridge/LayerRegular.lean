module

public import ANNSUedaBridge.LayerProduct

/-! # ANNS IV.6.13. Local representatives for products on the conormal powers. -/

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


theorem regular (r : S U 0) (a : H U n) :
    (degree C n).pred (U := U) (fun q : U => product (r.val q) (a.val q)) := by
  refine (degree_test _).mpr ⟨?_,fun q => product_zero (value_zero a q) _⟩
  apply (jets C (n+1)).locality
  intro q
  obtain ⟨V,hq,j,t,ht⟩ := r.property q
  let b : S V (n+1) := representativeSection t (n+1)
  let u := (degree C n).resHom j a
  refine ⟨V,hq,j,?_⟩
  have e : (fun x : V => product (r.val ⟨x.val,j.le x.property⟩)
      (a.val ⟨x.val,j.le x.property⟩)) = (b.val * u.val) := by
    funext x
    have hs : representativeValue t 0 x = r.val ⟨x.val,j.le x.property⟩ := congrFun ht x
    rw [← hs]
    exact product_lift (value_zero u x) _
  exact e.symm ▸ (show (jets C (n+1)).pred (b.val * u.val) from
    local_mul C _ b.property ((degree_test _).mp u.property).1)

def smul (r : S U 0) (a : H U n) : H U n := ⟨_,regular r a⟩

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
