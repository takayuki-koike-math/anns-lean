module

public import Oka.SteinFactorEmbedding

/-! The local frame equations lift sections to holomorphic functions on the ambient product. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable {j : TopCat.of X ⟶ TopCat.of W} {k : TopCat.of W ⟶ TopCat.of Y}
variable {P Q : Opens W} {w : W}
variable {s : I → C.Global}
open Cartesian


theorem linear_expression (b : Atlas B) (a : I → Coeff B.R V) :
    ∃ t : Coeff (ambient b I).R (pre (left Y (affine I)) V),
      ∀ z : pre (left Y (affine I)) V, (ambient b I).ev z t =
        ∑ i, B.ev ⟨z.val.1,z.property⟩ (a i) * z.val.2.val i := by
  let V' := pre (left Y (affine I)) V
  let l := fstMap b (euclidean_atlas I)
  let r := sndMap b (euclidean_atlas I)
  let j : V' ≤ pre (right Y (affine I)) ⊤ := fun _ _ => trivial
  choose c hc using axes I
  refine ⟨∑ i, pull l.ringMap V (a i) *
    ρ (ambient b I).R j (pull r.ringMap ⊤ (c i)),fun z => ?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,l.ev,(ambient b I).res,r.ev]
  exact congrArg (B.ev ⟨z.val.1,z.property⟩ (a i) * ·) (hc i z.val.2)

theorem Frame.extends (b : Atlas B) (d : Frame C B k s) :
    Extends C (ambient b I) (graph k s) := by
  intro P t x
  obtain ⟨V,hv,a,ha⟩ := d.localRep P t x
  obtain ⟨R,i,ho,hr⟩ := mem_nhds_iff.mp ha
  let D := P ⊓ pre k V ⊓ (⟨R,ho⟩ : Opens W)
  obtain ⟨u,hu⟩ := linear_expression b a
  refine ⟨D,inf_le_left.trans inf_le_left,⟨⟨x.property,hv⟩,hr⟩,pre (left Y (affine I)) V,
    fun _ h => h.1.2,u,?_⟩
  intro z
  exact (i z.property.2 z.property.1.1 z.property.1.2).trans
    (hu ⟨graph k s z,z.property.1.2⟩).symm
end Oka.Grauert.SteinFactor
