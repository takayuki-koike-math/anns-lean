module

public import ANNS.ChapterIII.EuclideanPotentials
public import Oka.ConvexInterpolation
public import Oka.ConvexReduction

/-! # ANNS §2.10. Unbounded holomorphic functions near the boundary of a holomorphically convex open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1580000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Oka.Stein Oka.Grauert Oka.Grauert.Convexity Metric Filter
variable {U V : Set (H n)} {z : H n}

/-- A set escaping every compact subset of a Stein space carries
    an unbounded global holomorphic function. -/
theorem unbounded_section {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {A : Oka.Stein.Functions X} (h : IsStein A) {S : Set X}
    (e : ¬IsCompact (closure S)) :
    ∃ s : A.R.obj.obj (op ⊤), ∀ r : ℝ, ∃ x ∈ S, r < ‖A.val s x‖ := by
  obtain ⟨D,i,c,d,g,j⟩ := unbounded_on isClosed_closure e
  obtain ⟨s,b⟩ := (interpolation_iff (atlas_of_stein h)).mp h D c d g
  refine ⟨s,fun r => ?_⟩
  obtain ⟨x,t⟩ := j r
  rw [← b] at t
  have u : {x | r < ‖A.val s x‖} ∈ 𝓝 x.val :=
    (isOpen_lt continuous_const (A.continuous s).norm).mem_nhds t
  obtain ⟨y,w,k⟩ := mem_closure_iff_nhds.mp (i x.property) _ u
  exact ⟨y,k,w⟩

theorem noncompact_at_boundary (i : V ⊆ Ω) (b : z ∈ closure V) (a : z ∉ Ω) :
    ¬IsCompact (closure ((Subtype.val : Ω → H n) ⁻¹' V)) := by
  intro c
  have h := (c.image continuous_subtypeVal).isClosed
  have d : V ⊆ (Subtype.val : Ω → H n) '' closure (Subtype.val ⁻¹' V) :=
    fun y hy => ⟨⟨y,i hy⟩,subset_closure hy,rfl⟩
  obtain ⟨x,_,rfl⟩ := closure_minimal d h b
  exact a x.property

theorem DomainConvex.unbounded (h : DomainConvex Ω) (i : V ⊆ Ω)
    (b : z ∈ closure V) (a : z ∉ Ω) :
    ∃ f : H n → ℂ, AnalyticOnNhd ℂ f Ω ∧ ∀ r : ℝ, ∃ y ∈ V, r < ‖f y‖ := by
  let := Ω.isOpen.isLocallyClosed.locallyCompactSpace
  obtain ⟨s,j⟩ := unbounded_section (domain_stein h) (noncompact_at_boundary i b a)
  let f := Oka.AnalyticSheaf.functionOfSection Ω ⊤ (E := H n) s
  refine ⟨f,?_,fun r => ?_⟩
  · simpa only [Oka.AnalyticSheaf.ambientOpen_top] using
      Oka.AnalyticSheaf.functionOfSection_analytic Ω ⊤ s
  obtain ⟨x,hx,e⟩ := j r
  have t : f x.val = (Oka.Stein.manifold (H n) Ω).val s x :=
    Oka.AnalyticSheaf.functionOfSection_value Ω ⊤ s ⟨x,trivial⟩
  exact ⟨x.val,hx,by rw [t]; exact e⟩

theorem DomainConvex.nonextension (h : DomainConvex Ω)
    (i : V ⊆ Ω) (o : IsOpen U) (p : z ∈ U) (b : z ∈ closure V) (a : z ∉ Ω) :
    ∃ f : H n → ℂ, AnalyticOnNhd ℂ f Ω ∧
      ¬∃ g : H n → ℂ, ContinuousOn g U ∧ EqOn g f V := by
  obtain ⟨r,t,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds p)
  have d : z ∈ closure (V ∩ closedBall z r) := by
    refine mem_closure_iff_nhds.mpr fun W l => ?_
    obtain ⟨y,⟨m,j⟩,q⟩ := mem_closure_iff_nhds.mp b _ (inter_mem l (closedBall_mem_nhds z t))
    exact ⟨y,m,q,j⟩
  obtain ⟨f,hf,j⟩ := h.unbounded (inter_subset_left.trans i) d a
  refine ⟨f,hf,?_⟩
  rintro ⟨g,hg,e⟩
  obtain ⟨s,m⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn (hg.mono k)
  obtain ⟨y,⟨v,l⟩,q⟩ := j s
  rw [← e v] at q
  exact q.not_ge (m y l)

end ANNS.ChapterIII.Cartan
