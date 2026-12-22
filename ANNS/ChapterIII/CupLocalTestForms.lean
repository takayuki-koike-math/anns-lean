module

public import ANNS.ChapterIII.CupLocalTest
public import ANNS.ChapterIII.CupLocalParameters
public import ANNS.ChapterI.FormDegreeBounds

/-! # Top periods and the local normalization by a signed simplex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 6000

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ChartedSubdivision

variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p n : ℕ} {U : Set M}

/-- Integrating any component of a scalar form above the real dimension gives zero. -/
theorem Diagram.periods_above_dimension (D : Diagram A Y) (c : D.Charted)
    (b : A.Pure n) (hp : 2*n < p) (α : ScalarForm A) : D.periods p α = 0 := by
  funext s
  obtain ⟨a,ha⟩ := c s
  have hd : a.dim = n :=
    (Atlas.dim_eq a.admitted (a.source (ha (SimplexCurrents.vertex p 0).property))).symm.trans (b _)
  have hr : Module.finrank ℝ (H a.dim) < p := by
    rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
    simpa only [H,Module.finrank_pi,Fintype.card_fin,hd] using hp
  rw [D.periods_eq s ⟨a,le_top⟩ ha]
  simp only [localIntegral,FormDegreeBounds.alternating_eq_zero p hr,
    ContinuousAlternatingMap.coe_zero,integral_zero,Pi.zero_apply]

/-- Stokes yields a top cocycle without a closedness assumption on the mixed form. -/
theorem Diagram.top_periods_closed (D : Diagram A Y) (c : D.Charted)
    (b : A.Pure n) (α : ScalarForm A) :
    differential Y ℂ (2*n) (D.periods (2*n) α) = 0 := by
  funext s
  obtain ⟨a,ha⟩ := c s
  rw [← D.stokes s ⟨a,le_top⟩ ha,D.periods_above_dimension c b (Nat.lt_succ_self _) α.exterior]

theorem top_periods_closed (b : A.Pure n) (α : ScalarForm A) :
    differential (Space A) ℂ (2*n) ((diagram A).periods (2*n) α) = 0 :=
  (diagram A).top_periods_closed (charted_diagram A) b α

/-- Vanishing uses only the values on the closed simplex. -/
theorem periods_avoid {α : ScalarForm A} (hc : Hodge.Carried α U)
    (s : (Space A) _⦋p⦌) (hs : ∀ x, s.val.down.hom x ∈ Uᶜ) :
    (diagram A).periods p α s = 0 := by
  obtain ⟨a,ha⟩ := charted_diagram A s
  rw [(diagram A).periods_eq s ⟨a,le_top⟩ ha]
  refine (localIntegral_mul (ξ := read a α) 0 ?_).trans (zero_mul _)
  intro x hx
  rw [zero_smul]
  apply hc ⟨a,le_top⟩ _ (a.to_domain (ha hx))
  rw [a.e.left_inv (a.source (ha hx))]
  change (realize s).choose (⟨x,hx⟩ : simplex p).val ∉ U
  rw [param_eq]
  exact hs _

namespace TopParameters
variable {o : ℤ}

/-- A closed face cannot meet a test region lying in the embedded interior. -/
theorem Signed.faces_avoid {s : ModelSpace (p+1) → M} (h : Signed A s o)
    (hi : InjOn s (simplex (p+1))) (hu : U ⊆ s '' interior (simplex (p+1))) :
    ∀ (i : Fin (p+2)) x, ((Space A).δ i (simplexOf h)).val.down.hom x ∈ Uᶜ := by
  intro i x
  change s (fromStandard (p+1) (x.down.map i.succAbove)).val ∉ U
  rw [fromStandard_face]
  intro he
  obtain ⟨y,hy,ey⟩ := hu he
  have eq := hi (interior_subset hy) (face_mem p i (fromStandard p x.down).property) ey
  have hp := GeometricIteration.inside_pos hy i
  rw [eq,barycentric_face,Fin.insertNth_apply_same] at hp
  exact (lt_irrefl _) hp

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)

/-- Integration on a single signed cell suffices for tests carried by its interior. -/
theorem Signed.integral_of_carried {s : ModelSpace p → M} (h : Signed A s o)
    (ho : o = 1 ∨ o = -1) (hi : InjOn s (simplex p)) (hu : U ⊆ s '' interior (simplex p))
    {α : ScalarForm A} (hc : Hodge.Carried α U) :
    Hodge.integral g α = o • (diagram A).periods p α (simplexOf h) := by
  have he := on_simplex h
  have hs (y : M) (hy : y ∉ s '' simplex p) : Hodge.value g α y = 0 :=
    Hodge.Carried.value_zero g hc y (fun m => hy (image_mono interior_subset (hu m)))
  rw [Hodge.integral,← setIntegral_eq_integral_of_forall_compl_eq_zero hs,← he.image_eq]
  obtain ⟨a,ha,_,hr⟩ := h
  apply (diagram A).cell_integral g (charted_diagram A) α _ a _ _ ho
  · exact hr.congr fun _ hx => congrArg a.e (he hx).symm
  · intro u h₁
    rw [he h₁]
    exact ha h₁
  · intro u h₁ v h₂ e
    rw [he h₁,he h₂] at e
    exact hi h₁ h₂ e

end TopParameters
end ANNS.ChapterIII.IntersectionCup
