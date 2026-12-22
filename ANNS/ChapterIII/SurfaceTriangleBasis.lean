module

public import ANNS.ChapterIII.SurfaceTriangleCocycle

/-! # ANNS III.2.141. A unit coordinate on top-dimensional integral Čech cocycles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.SurfaceDegree

open ANNS.CechCochains ANNS.Integral ANNS.Integral.NonnegativeCohomology

variable {X ι : Type} {U : ι → Set X} {i j k l : ι} {x : X}
set_option backward.defeqAttrib.useBackward true

variable [LinearOrder ι]

theorem alternating_sum (h : OrderTwo U) (f : Face U)
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l) :
    mass f j k l - mass f i k l + mass f i j l - mass f i j k = 0 := by
  by_cases he : f.has i ∧ f.has j ∧ f.has k ∧ f.has l
  · simp only [mass,he.1,he.2.1,he.2.2.1,he.2.2.2,and_self,ite_true,orient]
    abel
  have u : mass f j k l = 0 := by
    by_contra hn
    obtain ⟨a,b,c,d⟩ := mass_four h f hj hk hl hi hn
    exact he ⟨d,a,b,c⟩
  have v : mass f i k l = 0 := by
    by_contra hn
    obtain ⟨a,b,c,d⟩ := mass_four h f hi hk hl hj hn
    exact he ⟨a,d,b,c⟩
  have w : mass f i j l = 0 := by
    by_contra hn
    obtain ⟨a,b,c,d⟩ := mass_four h f hi hj hl hk hn
    exact he ⟨a,b,d,c⟩
  have z : mass f i j k = 0 := not_ne_iff.mp fun hn => he (mass_four h f hi hj hk hl hn)
  rw [u,v,w,z,sub_self,add_zero,sub_self]

def atom (f : Face U) : C U 2 := fun t => mass f (t.val 0) (t.val 1) (t.val 2)

theorem atom_value (f : Face U) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    value (atom f) i j k = mass f i j k := value_def _ hi hj hk

def generator (h : OrderTwo U) (f : Face U) : Z U :=
  ⟨atom f,LinearMap.mem_ker.mpr (by
    funext t
    obtain ⟨x,hx⟩ := t.property
    rw [d₂,atom_value f (hx 1) (hx 2) (hx 3),atom_value f (hx 0) (hx 2) (hx 3),
      atom_value f (hx 0) (hx 1) (hx 3),atom_value f (hx 0) (hx 1) (hx 2)]
    exact alternating_sum h f (hx 0) (hx 1) (hx 2) (hx 3))⟩

theorem generator_value (h : OrderTwo U) (f t : Face U) :
    evaluate U (generator h f).val t = if t = f then 1 else 0 := by
  obtain ⟨x,hi,hj,hk⟩ := t.common
  exact (atom_value f hi hj hk).trans (mass_iff f t)

end ANNS.ChapterIII.SurfaceDegree