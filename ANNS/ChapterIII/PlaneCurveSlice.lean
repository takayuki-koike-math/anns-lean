module

public import ANNS.ChapterIII.IndependentEquations
public import ANNS.ChapterIII.AdjunctionClosed

/-! # ANNS Exercise III.3. A smooth reduced curve on a surface has adapted slice coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open Adjunction Atlas
variable {Z : Set X} {p : Z} (a : A.Pure 2)

theorem component_zero (L : HolBundle.Object A 1) (s : ∀ x,L.V x) {i : L.data.I}
    {x : X} (hi : x ∈ L.data.U i) : component L s i x = 0 ↔ s x = 0 := by
  constructor
  · intro h
    have e : L.data.read i x (s x) = 0 := by
      funext j
      rw [Subsingleton.elim j 0]
      exact h
    rw [← L.data.write_read hi (s x),e,map_zero]
  · intro h
    rw [component,h,map_zero]
    rfl

theorem independent (g : X → ℂ) (hg : A.Good g p.val)
    (hn : grad a p.val g p.val ≠ 0) (he : ∀ᶠ x in 𝓝 p.val,x ∈ Z ↔ g x = 0) :
    IndependentEquations A p 1 := by
  let u := a.coord p.val
  let v := g ∘ u.symm
  refine ⟨localChart a p.val,a.admitted _,a.mem _,fun z _ => v z,?_,?_,?_⟩
  · exact (analyticAt_pi_iff (f:=fun _ : Fin 1 => v)).mpr fun _ =>
      (Atlas.good_iff (a.admitted _) (a.mem _)).mp hg
  · rw [linearIndependent_unique_iff]
    intro e
    apply hn
    ext y
    exact DFunLike.congr_fun e y
  · filter_upwards [he,u.open_source.eventually_mem (a.mem _)] with x h hx
    change x ∈ Z ↔ (fun _ : Fin 1 => g (u.symm (u x))) = (0 : H 1)
    rw [u.left_inv hx,h]
    exact ⟨fun he => funext fun _ => he,fun e => congrFun e 0⟩

variable [T2Space X] [SecondCountableTopology X]
    {D : Weil.Divisor A.object} (hd : Intersection.Reduced D)

include a hd in
theorem slice_of_regular (e : Weil.support D = Z)
    (hr : p.val ∈ Reduction.regularPart A.object Z) : Nonempty (Slice.Frame A p 1 1) := by
  have hx : p.val ∈ Reduction.regularPart A.object (Weil.support D) := e.symm ▸ hr
  let L := divisorLine (A:=A) D
  obtain ⟨i,hi⟩ := L.data.cover p.val
  have h := independent a (p:=p) (component L (defining hd) i)
    (component_good _ _ (defining_good hd p.val) hi) (defining_simple a hd hx i hi)
  have he : ∀ᶠ x in 𝓝 p.val, x ∈ Z ↔ component L (defining hd) i x = 0 := by
    filter_upwards [(L.data.U i).isOpen.eventually_mem hi] with x hx
    rw [component_zero L _ hx,defining_zero hd,e]
  obtain ⟨m,hm,hf⟩ := (h he).frame
  have hu : m = 1 := by rw [a _] at hm; omega
  exact hu ▸ hf


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
