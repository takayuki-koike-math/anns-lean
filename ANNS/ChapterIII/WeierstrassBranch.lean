module

public import ANNS.ChapterIII.WeierstrassCompact

/-! # Bad values of a finite projection in the topological sense

Multiple roots can persist over an open set. For a finite proper open
map, being evenly covered at a point is exactly local constancy of the
cardinality of the underlying fiber. Hence the actual bad values are a
subcomplex independently of the multiplicities in the defining equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Filter Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift
open FiniteLift ComplexGeometry.AnalyticGeometry

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} {T : Triangulation Y ι}

def branchValues (p : X → Y) : Set Y :=
  {y | ¬ IsEvenlyCovered p y (p ⁻¹' {y})}

def jumps {D : Type} (g : Y → D) : Set Y :=
  {y | ¬ ∀ᶠ z in 𝓝 y, g z = g y}

theorem evenly_iff [T2Space X] (hp : IsProperMap p) (ho : IsOpenMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) (y : Y) :
    IsEvenlyCovered p y (p ⁻¹' {y}) ↔
      ∀ᶠ z in 𝓝 y, (p ⁻¹' {z}).ncard = (p ⁻¹' {y}).ncard := by
  constructor
  · rintro ⟨hd,U,hy,hu,hpU,e,he⟩
    filter_upwards [hu.mem_nhds hy] with z hz
    have h : IsEvenlyCovered p z (p ⁻¹' {y}) := ⟨hd,U,hz,hu,hpU,e,he⟩
    exact (Nat.card_congr h.fiberHomeomorph.toEquiv).symm
  intro hc
  obtain ⟨U,hs,hu,hy⟩ := mem_nhds_iff.mp hc
  have hv : IsCoveringMap (U.restrictPreimage p) := by
    apply covering_of_constant_fibers hp.continuous.restrictPreimage (ho.restrictPreimage _)
      (hp.isClosedMap.restrictPreimage _)
    · intro z
      let := (hf z.val).to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_injective _ (fiberEquiv p z).injective)
    intro z t
    have he (x : U) : (p ⁻¹' {x.val}).ncard = (p ⁻¹' {y}).ncard := hs x.property
    exact (Nat.card_congr (fiberEquiv p z)).trans (((he z).trans (he t).symm).trans
      (Nat.card_congr (fiberEquiv p t)).symm)
  exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage U hu (hu.preimage hp.continuous) hv y hy

theorem jumps_on_faces [T2Space Y] {D : Type} {g : Y → D}
    (h : ∀ {y z}, Shared T y z → g y = g z) : OnFaces T (jumps g) := by
  have he (y : Y) : y ∈ jumps g ↔ y ∈ closure {w | g w ≠ g y} := by
    rw [mem_closure_iff_frequently]
    simp only [jumps,mem_ofPred_eq,Filter.Frequently,ne_eq,not_not]
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hy' : ∀ᶠ z in 𝓝 y, g z = g y := not_not.mp hy
    filter_upwards [hy',eventually_eventually_nhds.mpr hy'] with z hz hz'
    exact fun hn => hn (by rw [hz]; exact hz')
  intro y z hyz hy
  apply (he z).mpr
  rw [← h hyz]
  exact (closure_on_faces (T := T) (A := {w | g w ≠ g y})
    (fun e h' eq => h' ((h e).trans eq))).shared hyz ((he y).mp hy)

theorem branch_on_faces [T2Space X] [T2Space Y] (hp : IsProperMap p) (ho : IsOpenMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (h : ∀ {y z}, Shared T y z → (p ⁻¹' {y}).ncard = (p ⁻¹' {z}).ncard) :
    OnFaces T (branchValues p) := by
  have he : branchValues p = jumps (fun y => (p ⁻¹' {y}).ncard) :=
    Set.ext (fun y => not_congr (evenly_iff hp ho hf y))
  rw [he]
  exact jumps_on_faces h

variable {n d : ℕ} {I : Type}
    {a : Y → Fin n → ℂ} {b : I → Fin d → Y → ℂ}

/-- This includes the non-generically-squarefree case and degree zero. -/
theorem Stratifies.branches [T2Space Y] (h : Stratifies a b T) (ha : Continuous a) :
    OnFaces T (branchValues (proj a)) ∧
    ∀ i, OnFaces T (jumps fun y => (cut a b i ∩ (proj a) ⁻¹' {y}).ncard) :=
  ⟨branch_on_faces (proper ha) (isOpenMap ha) (finite a) h.total,
    fun i => jumps_on_faces (h.marked i)⟩

/-- An arbitrary real finite-dimensional base germ, including complex
bases viewed over the reals. One triangulation records all fiber counts,
the multiple-root locus, the genuine non-covering values and all changes
of cut cardinality. The total space carries all the prescribed cuts. -/
theorem strata_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite I] {a : E → Fin n → ℂ} {b : I → Fin d → E → ℂ}
    (ha : ∀ i, AnalyticAt ℝ (fun t => a t i) 0) (hb : ∀ i j, AnalyticAt ℝ (b i j) 0)
    {O : Set E} (ho : O ∈ 𝓝 0) :
    ∃ V : Set E, IsOpen V ∧ 0 ∈ V ∧ V ⊆ O ∧
      ∃ ι : Type, ∃ T : Triangulation V ι,
        Stratifies (family V a) (marks V b) T ∧
        OnFaces T {y | ((proj (family V a)) ⁻¹' {y}).ncard < n} ∧
        OnFaces T (branchValues (proj (family V a))) ∧
        (∀ i, OnFaces T (jumps fun y =>
          (cut (family V a) (marks V b) i ∩ (proj (family V a)) ⁻¹' {y}).ncard)) ∧
        ∃ κ : Type, ∃ R : Triangulation (locus (family V a)) κ,
          ∀ i, OnFaces R (cut (family V a) (marks V b) i) := by
  have he : ∀ᶠ y in 𝓝 (0 : E), ∀ i, AnalyticAt ℝ (fun t => a t i) y :=
    eventually_all.mpr fun i => (ha i).eventually_analyticAt
  have he' : ∀ᶠ y in 𝓝 (0 : E), ∀ i j, AnalyticAt ℝ (b i j) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hb i j).eventually_analyticAt
  let P := fun t y => Complex.normSq (test a b t y)
  have hp (t) : AnalyticAt ℝ (P t) 0 := by
    have hr := (Complex.reCLM.analyticAt _).comp (analytic_test ha hb t)
    have hi := (Complex.imCLM.analyticAt _).comp (analytic_test ha hb t)
    exact (hr.mul hr).add (hi.mul hi)
  have H : O ∩ ({y | ∀ i, AnalyticAt ℝ (fun t => a t i) y} ∩
      {y | ∀ i j, AnalyticAt ℝ (b i j) y}) ∈ 𝓝 (0 : E) :=
    inter_mem ho (inter_mem he he')
  obtain ⟨V,hV,h0,hs,ι,T,ht⟩ := finite_dimensional E _ P hp _ H
  simp only [P,Complex.normSq_eq_zero] at ht
  obtain ⟨hm,hc⟩ := reduce_tests ht
  have hA : ∀ i, AnalyticOnNhd ℝ (fun t => a t i) V := fun i y hy => (hs hy).2.1 i
  have hB : ∀ i j, AnalyticOnNhd ℝ (b i j) V := fun i j y hy => (hs hy).2.2 i j
  have hcont : Continuous (family V a) :=
    continuous_pi fun i => continuous_iff_continuousAt.mpr fun y =>
      (hA i _ y.property).continuousAt.comp continuous_subtypeVal.continuousAt
  obtain ⟨hv,hj⟩ := hc.branches hcont
  exact ⟨V,hV,h0,fun _ hy => (hs hy).1,ι,T,hc,hm,hv,hj,lift_domain hA hB hc⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
