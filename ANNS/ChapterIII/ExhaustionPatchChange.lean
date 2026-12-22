module

public import ANNS.ChapterIII.ExhaustionLocalData

/-! # ANNS III.2.185. Modification inside a single ambient patch -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Space
open scoped Topology ContDiff
variable {X : Type} [TopologicalSpace X] {A : Oka.Stein.Functions X}
variable {x : X} {U W : Opens X} {L : Set X}
variable {f g : X → ℝ}
open Strict
open ANNS.RegularizedMax
variable (M : Kernel 1) {n : ℕ}

/-- A potential can be required to be exactly a squared ambient norm
    near the marked point. -/
def QuadraticAt (A : Oka.Stein.Functions X) (v : X → ℝ) (x : X) : Prop :=
  ∃ a : Plurisubharmonic.Space.Patch A x, v =ᶠ[𝓝 x] distanceSq (a.j x) ∘ a.j

/-- Compact support of the change inside the patch allows global gluing
    without any regularity assumption on its boundary. -/
structure Change (A : Oka.Stein.Functions X) (f : X → ℝ) (x : X)
    (W : Opens X) (K : Set X) (g : X → ℝ) : Prop where
  mem : x ∈ W
  contained : K ⊆ W
  compact : IsCompact K
  positive : ∀ y ∈ W, PositiveAt A g y
  nonneg : ∀ y ∈ W, 0 ≤ g y
  zero : ∀ y ∈ W, g y = 0 ↔ y = x
  agrees : ∀ y ∈ W, y ∉ K → g y = f y
  quadratic : QuadraticAt A g x

theorem inner_radius {p : H n} {Ω : Set (H n)} (o : IsOpen Ω) (h : p ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ {z | distanceSq p z ≤ r} ⊆ Ω := by
  obtain ⟨u,d,i⟩ := small_ball o h
  exact ⟨min (u/2) 1,lt_min (half_pos d) one_pos,min_le_right _ _,
    fun _ hx => i (lt_of_le_of_lt hx ((min_le_left _ _).trans_lt (half_lt_self d)))⟩

include M in
theorem apply_patch (a : Plurisubharmonic.Space.Patch A x)
    {Ω : Set (H a.dim)} (o : IsOpen Ω) (w : a.ClosedIn Ω)
    {F G : H a.dim → ℝ} (s : ContDiffOn ℝ ∞ G Ω)
    (b : ContDiffOn ℝ 2 F Ω) (c : StrictOn Ω (Plane.ofReal F))
    (e : ∀ y ∈ a.base, f y = F (a.j y) ∧ f y = G (a.j y))
    (l : ∀ y, 5 ≤ f y) :
    ∃ (W : Opens X) (K : Set X) (g : X → ℝ), W ≤ a.base ∧ Change A f x W K g := by
  let p := a.j x
  let t := distanceSq p
  obtain ⟨r,d,u,i⟩ := inner_radius o (w.1 a.center)
  have j : region p r ⊆ Ω := fun z hz => i (show t z < r from hz).le
  obtain ⟨δ,h,v⟩ := local_parameter M p r o b c (compact_closed_ball p r
    (distance_smooth p).continuous) i
  let W : Opens X := ⟨(a.base : Set X) ∩ a.j ⁻¹' region p r,
    a.on_base.isOpen_inter_preimage a.base.isOpen (region_open _ _)⟩
  let K : Set X := (a.base : Set X) ∩ a.j ⁻¹' {z | t z ≤ r/2}
  let g (y : X) := rounded M r δ (f y) (t (a.j y))
  have m : x ∈ W := ⟨a.mem,((distance_zero p p).mpr rfl).trans_lt d⟩
  have a₀ (y : X) (hy : y ∈ W) : a.j y ∈ Ω := j hy.2
  have n : K ⊆ W := fun y hy => ⟨hy.1,lt_of_le_of_lt hy.2 (half_lt_self d)⟩
  have k : IsCompact K := compact_patch (U := a.base) (j := a.j) a.pres.embedding w.2
    (compact_closed_ball p (r/2) (distance_smooth p).continuous)
    (fun z hz => i ((show t z ≤ r/2 from hz).trans (half_lt_self d).le))
  refine ⟨W,K,g,fun _ hy => hy.1,m,n,k,?_,?_,?_,?_,?_⟩
  · intro y hy
    let q : Plurisubharmonic.Space.Patch A y := ⟨a.base,hy.1,a.dim,a.j,a.pres⟩
    constructor
    · refine ⟨q,region p r,modified M p r δ G,region_open _ _,hy.2,?_,?_⟩
      · exact fun z hz => (modified_smooth M p r h (s.contDiffAt (o.mem_nhds (j hz)))
          le_rfl).contDiffWithinAt
      filter_upwards [W.isOpen.mem_nhds hy] with z hz
      exact congrArg (fun d => rounded M r δ d (t (a.j z))) (e z hz.1).2
    · refine ⟨q,region p r,modified M p r δ F,region_open _ _,hy.2,⟨?_,?_⟩,?_⟩
      · exact fun z hz => (modified_smooth M p r h (b.contDiffAt (o.mem_nhds (j hz)))
          (by simp)).contDiffWithinAt
      · exact fun z hz => v z (show t z < r from hz).le
      filter_upwards [W.isOpen.mem_nhds hy] with z hz
      exact congrArg (fun d => rounded M r δ d (t (a.j z))) (e z hz.1).1
  · exact fun y _ => (FubiniStudy.sq_nonneg _).trans (rounded_ge M r δ (f y) (t (a.j y)))
  · intro y hy
    refine (rounded_zero M r δ (f y) (t := t (a.j y)) (FubiniStudy.sq_nonneg _)).trans
      ((distance_zero p (a.j y)).trans ⟨?_,fun e => congrArg a.j e⟩)
    intro z
    have m : (⟨y,hy.1⟩ : a.base) = ⟨x,a.mem⟩ := a.pres.embedding.injective z
    exact congrArg Subtype.val m
  · intro y hy hy'
    exact unchanged M d u (le_of_not_ge fun t' => hy' ⟨hy.1,t'⟩)
      (show t (a.j y) < r from hy.2).le (l y) δ
  · have e₀ : f =ᶠ[𝓝 x] G ∘ a.j := by
      filter_upwards [a.base.isOpen.mem_nhds a.mem] with y hy
      exact (e y hy).2
    have w₀ : ContinuousAt f x :=
      ((s.continuousOn.continuousAt (o.mem_nhds (a₀ x m))).comp a.continuousAt).congr e₀.symm
    exact ⟨a,at_zero M r h w₀ ((distance_smooth p).continuous.continuousAt.comp a.continuousAt)
      ((distance_zero p p).mpr rfl)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
