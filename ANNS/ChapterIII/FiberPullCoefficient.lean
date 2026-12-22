module

public import ANNS.ChapterIII.FiberPullRestriction
public import ANNS.ChapterIII.FiberLaurentMultiplication

/-! # ANNS III.2.209. The coefficient of a pulled-back class times a scalar fiber function. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2820000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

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
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars
variable (y y' : BaseCycles P) (g g' : Sections P A) (c : ℂ)
variable {n : ℤ} (e : Overlap.Untwisted (adjust a u) n)
variable {φ : ℂ → ℂ}

def FiberValues (g : Sections P A) (φ : ℂ → ℂ) : Prop :=
  ∀ i x, x ∈ P.U i → ∀ w ∈ A, ∀ d : Line.insert P u i x w ∈ domain P A,
    values P A g ⟨_,d⟩ = φ w

theorem fiber_const (A : Opens ℂ) : FiberValues P u (const P A c) (fun _ => c) :=
  fun _ _ _ _ _ _ => rfl

theorem fiber_power (hm : 0 < m) (t : Trivializes P u m)
    (b : Kazama.Space (powerImage A hm)) :
    FiberValues P u (t.pull hm r b) (Kazama.extend (Kazama.values A (powerPull A hm b))) := by
  intro i x hi w hw d
  rw [t.pull_eval,Kazama.extend_eq _ hw,powerPull_eval]
  exact congrArg (Kazama.values _ b) (Subtype.ext (t.insert hi w))

theorem class_local (v : Cycles P A) :
    firstClass P u h r p (local_cocycle P u h r p v.property) = project P A v := by
  apply (fromCochain_eq P _ v.val (closed P u h r p (local_cocycle P u h r p v.property))
    v.property).mpr
  refine ⟨0,?_⟩
  let t : Cochain P A 1 := v.val
  change differential P A 0 0 = writeOne P u h r p (pairwise P u h r p t) - t
  rw [write_local,sub_self,map_zero]

include h r p in
theorem local_product (v : FiberValues P u g φ)
    (hi : x ∈ P.U i) (hj : x ∈ P.U j) (hw : w ∈ A) :
    localOne P u (cupCochain P y g) i j x w = entry P y i j x * φ w := by
  have d := (p.insert_mem u h r hi).mpr hw
  have a := cup_entry P y g (i := i) (j := j) (z := Line.insert P u i x w) ⟨d,hi⟩ ⟨d,hj⟩
  exact a.trans (congrArg (fun z => entry P y i j x * z) (v i x hi w hw d))

theorem part_product (v : FiberValues P u g φ) (hf : AnalyticOnNhd ℂ φ A) :
    part P u r (local_cocycle P u h r p (cup_closed P y g)) e = expand A φ n • y := by
  apply Scalar.ext_cycle
  intro i j x hi hj
  rw [part_value P u r e _ hi hj,Scalar.entry_smul B _ _ _ hi hj,mul_comm]
  exact expand_of_product r hf _ (fun _ hw => local_product P u h r p y g v hi hj hw) n

theorem cup_coefficient (x₀ : BaseOne B)
    (v : FiberValues P u g φ) (hf : AnalyticOnNhd ℂ φ A) :
    baseCoeff P u h r p l (cup P l A x₀ g) e = expand A φ n • x₀ := by
  obtain ⟨y,rfl⟩ := base_surjective P l x₀
  rw [cup_apply,← class_local P u h r p,baseCoeff_formula]
  have a := part_product P u h r p y g e v hf
  exact (congrArg (baseProjection P l) a).trans (map_smul _ _ _)

end ANNS.ChapterIII.FiberExpansion.Line


