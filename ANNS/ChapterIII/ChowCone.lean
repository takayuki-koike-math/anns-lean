module

public import ANNS.ChapterIII.BlowdownOffCenter
public import ANNS.ChapterIII.AnalyticIn
public import ANNS.ChapterIII.OkaProperImages
public import ANNS.ChapterIII.ComplexModels

/-! # III.2.172. The affine cone as a proper image of the tautological bundle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.Chow

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set Filter ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas Tautological
open scoped Topology LinearAlgebra.Projectivization
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (b : E ≃L[ℂ] H (n+1)) {A : Set (ℙ ℂ E)}

/-- Including the vertex exactly when the original set is nonempty. -/
def cone (A : Set (ℙ ℂ E)) : Set E :=
  beta b '' (Tautological.line b ⁻¹' A)

theorem cone_iff {v : E} :
    v ∈ cone b A ↔ ∃ p ∈ A, v ∈ p.submodule := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨Tautological.line b z,hz,incident b z⟩
  · rintro ⟨p,hp,hv⟩
    exact ⟨Tautological.insert b p v hv,hp,rfl⟩

theorem mem_cone {v : E} (hv : v ≠ 0) :
    v ∈ cone b A ↔ Projectivization.mk ℂ v hv ∈ A := by
  rw [cone_iff]
  constructor
  · rintro ⟨p,hp,hv'⟩
    rwa [Tautological.line_eq hv hv']
  · exact fun h ↦ ⟨_,h,Tautological.mem_line v hv⟩

theorem smul_cone {v : E} (hv : v ∈ cone b A) (t : ℂ) : t • v ∈ cone b A := by
  obtain ⟨p,hp,h⟩ := (cone_iff b).mp hv
  exact (cone_iff b).mpr ⟨p,hp,p.submodule.smul_mem t h⟩

theorem smul_iff {v : E} {t : ℂ} (ht : t ≠ 0) :
    t • v ∈ cone b A ↔ v ∈ cone b A := by
  refine ⟨fun h ↦ ?_,fun h ↦ smul_cone b h t⟩
  simpa only [inv_smul_smul₀ ht] using smul_cone b h t⁻¹

/-- The point of using the total space is that this projection remains proper at 0. -/
theorem analytic_cone (h : (ProjectiveAtlas.atlas b).AnalyticSubset A) :
    (via b).AnalyticSubset (cone b A) := by
  let := b.symm.toLinearEquiv.finiteDimensional
  let := FiniteDimensional.proper ℂ E
  have t := (Tautological.example_2_14_tautological b).1
  have l := Atlas.analytic_preimage h (Tautological.projection b)
  have c : IsClosed (Tautological.line b ⁻¹' A) := Oka.Stein.AnalyticSubset.closed l
  apply (AnalyticGeometry.atlas_iff _).mp
  exact AnalyticGeometry.analytic_proper_image (Atlas.morphism (beta_hol b))
    (example_2_31_i t)
    (example_2_31_i (via b).manifold)
    ((AnalyticGeometry.atlas_iff _).mpr l)
    ((Tautological.proper b).comp c.isProperMap_subtypeVal)

theorem equations_at_zero (h : (ProjectiveAtlas.atlas b).AnalyticSubset A) :
    Oka.Second.AnalyticSetAt (cone b A) 0 := by
  obtain ⟨U,hU,r,s,e⟩ := Atlas.definition_2_27.mp (analytic_cone b h) 0
  refine ⟨r,fun i ↦ Atlas.extend (s i),?_,?_⟩
  · intro i
    have a : AnalyticAt ℂ (Atlas.extend (s i) ∘ b.symm) (b 0) :=
      Atlas.extend_good (s i) hU
    simpa only [Function.comp_assoc,ContinuousLinearEquiv.symm_comp_self,
      Function.comp_id] using a.comp (b.analyticAt _)
  · filter_upwards [U.isOpen.mem_nhds hU] with x hx
    exact (e ⟨x,hx⟩).trans (forall_congr' fun i ↦
      iff_of_eq (congrArg (· = 0) (Atlas.extend_eq (s i) ⟨x,hx⟩).symm))

end ANNS.ChapterIII.ComplexGeometry.Chow
