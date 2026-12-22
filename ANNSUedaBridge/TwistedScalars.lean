module

public import ANNSUedaBridge.TwistedClasses

/-! # ANNS IV.3.7. Pointwise coordinate formulas for the scalar action on twisted cocycles -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
namespace PolynomialLift

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open UedaEstimate UedaEstimate.Bundle
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable (B : ComplexGeometry.Atlas X) {a : Edges U Torus}
variable {M : Modules.Mod B.object.space.toRingedSpace}
variable (b : ∀ i, Frame M (U i))
variable {W : Opens X} {i j k : I} {s : I → X → ℂ} {l m : I → I → X → ℂ}
open Coherence ANNS.NonnegativeCohomology
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
open Oka.Grauert.AnalyticSpace
variable (S : IsComplexSpace B.object)


variable [SectionTopology.Cech.Models (X := Scalar.smooth B S) M]
open scoped Topology

variable {x : X} (z y : cycles B S M U)

omit [SectionTopology.Cech.Models (X := Scalar.smooth B S) M] in
theorem read_on (z : UedaEstimate.Bundle.Cochains M U 1) (hi : x ∈ U i) (hj : x ∈ U j) :
    let W := meet (X := X) U ![i,j]
    let p : W := ⟨x,by intro k; fin_cases k; exact hi; exact hj⟩
    let t : W ≤ U i := fun _ hx => hx 0
    read B b z i j x = B.object.value p (val (b i) t (z ![i,j])) := by
  intro W p t
  have e := Twist.edge_value B b z (i:=i) (j:=j) t (fun _ hx => hx 1) p
  unfold edge part at e
  rw [res_id] at e
  exact e.symm

theorem read_add (hi : x ∈ U i) (hj : x ∈ U j) :
    read B b (z + y).val i j x = read B b z.val i j x + read B b y.val i j x := by
  rw [read_on B b _ hi hj,read_on B b _ hi hj,read_on B b _ hi hj]
  rw [Submodule.coe_add,Pi.add_apply,map_add,map_add]

theorem read_smul (c : ℂ) (hi : x ∈ U i) (hj : x ∈ U j) :
    read B b (c • z).val i j x = c * read B b z.val i j x := by
  rw [read_on B b _ hi hj,read_on B b _ hi hj]
  let W := meet (X := X) U ![i,j]
  let p : W := ⟨x,by intro k; fin_cases k; exact hi; exact hj⟩
  let t : W ≤ U i := fun _ hx => hx 0
  let r : Descent.R B.object.space.toRingedSpace W := Oka.Transfer.ρ (Scalar.smooth B S).R (show W ≤ ⊤ from le_top)
    ((Scalar.smooth B S).scalars c)
  change B.object.value p (val (b i) t (r • z.val ![i,j])) = c * _
  rw [map_smul,smul_eq_mul,map_mul]
  unfold r
  rw [Scalar.smooth_scalars]
  exact congrArg (fun c => c * B.object.value p (val (b i) t (z.val ![i,j]))) (B.object.value_const p c)

end PolynomialLift
end
end ANNS.ChapterIV.JetTopology
