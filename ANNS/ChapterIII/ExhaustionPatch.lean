module

public import ANNS.ChapterIII.ExhaustionBall
public import ANNS.ChapterIII.ExhaustionProfile
public import ANNS.ChapterIII.PshSpaceOn

/-! # ANNS III.2.185–187. Strict exhaustions on small relatively closed patches -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1380000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Space
open scoped Topology ContDiff
variable {X : Type} [TopologicalSpace X] {A : Oka.Stein.Functions X}
variable {x : X} {U W : Opens X} {L : Set X}

/-- Logarithmic potentials are constructed on genuine ambient balls,
    also at singular points of the complex space. -/
theorem patch (a : Plurisubharmonic.Space.Patch A x) {Ω : Set (H a.dim)} (k : a.ClosedIn Ω)
    {r : ℝ} (d : 0 < r) (i : region (a.j x) r ⊆ Ω) :
    ∃ V : Opens X, V ≤ a.base ∧ x ∈ V ∧
      ∃ v : X → ℝ, Profile V {x} v ∧ CkStrictOn A ∞ v V := by
  let p := a.j x
  let D := region p r
  let g := logarithmic p r (Real.log r)
  let V : Opens X := ⟨(a.base : Set X) ∩ a.j ⁻¹' D,
    a.on_base.isOpen_inter_preimage a.base.isOpen (region_open _ _)⟩
  have z : p ∈ D := lt_of_eq_of_lt ((distance_zero p p).mpr rfl) d
  refine ⟨V,fun _ u => u.1,⟨a.mem,z⟩,g ∘ a.j,⟨?_,?_,?_⟩,?_⟩
  · intro c
    change IsCompact (((a.base : Set X) ∩ a.j ⁻¹' D) ∩ {y | g (a.j y) ≤ c})
    rw [inter_assoc]
    exact compact_patch (U := a.base) (j := a.j) a.pres.embedding k.2
      (log_compact p r (Real.log r) c) (inter_subset_left.trans i)
  · intro y hy
    exact (log_normalized (p := p) (z := a.j y) hy.2).1
  · intro y hy
    refine (log_normalized (p := p) (z := a.j y) hy.2).2.trans ⟨?_,?_⟩
    · intro u
      have f : (⟨y,hy.1⟩ : a.base) = ⟨x,a.mem⟩ := a.pres.embedding.injective u
      exact congrArg Subtype.val f
    · exact fun u => congrArg a.j (show y = x from u)
  · intro y hy
    exact ⟨⟨a.base,hy.1,a.dim,a.j,a.pres⟩,D,g,region_open _ _,hy.2,
      ⟨log_smooth _ _ _,log_strict _ _ _⟩,.rfl⟩

theorem around (b : Oka.Grauert.LocalEmbeddings A) (u : x ∈ U) :
    ∃ V : Opens X, V ≤ U ∧ x ∈ V ∧
      ∃ v : X → ℝ, Profile V {x} v ∧ CkStrictOn A ∞ v V := by
  obtain ⟨a⟩ := Plurisubharmonic.Space.Patch.exists_of b x
  obtain ⟨Ω,o,hx,_,W,l,t,k,h⟩ := a.window (P := fun y => y ∈ U) (U.isOpen.eventually_mem u)
    (univ_mem : univ ∈ 𝓝 (a.j x))
  obtain ⟨r,d,i⟩ := small_ball o hx
  obtain ⟨V,j,y,v,z,e⟩ := patch (a.cut l t) k d i
  exact ⟨V,j.trans h,y,v,z,e⟩

/-- Centre the potentials at exactly the prescribed finite set. -/
theorem around_finite [T2Space X] (b : Oka.Grauert.LocalEmbeddings A)
    (k : L.Finite) (l : L ⊆ U) :
    ∃ V : Opens X, V ≤ U ∧ L ⊆ V ∧
      ∃ v : X → ℝ, Profile V L v ∧ CkStrictOn A ∞ v V := by
  let := k.to_subtype
  obtain ⟨N,h,e⟩ := k.t2_separation
  let B (i : L) : Opens X := U ⊓ ⟨N i.val,(h i.val).2⟩
  choose V t w s p q using fun i : L =>
    around b (x := i.val) (U := B i) ⟨l i.property,(h i.val).1⟩
  have d (i j : L) (z) (hz : z ∈ V i) (uz : z ∈ V j) : i = j :=
    Subtype.ext (e.elim_set i.property j.property z (t i hz).2 (t j uz).2)
  obtain ⟨f,c,j⟩ := paste w d p
  refine ⟨iSup V,iSup_le (fun i => (t i).trans inf_le_left),
    fun y hy => le_iSup V ⟨y,hy⟩ (w ⟨y,hy⟩),f,c,?_⟩
  intro z hz
  obtain ⟨i,r⟩ := Opens.mem_iSup.mp hz
  exact Extends.congr (q i z r) (Filter.eventuallyEq_of_mem ((V i).isOpen.mem_nhds r) (j i))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
