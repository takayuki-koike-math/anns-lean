module

public import ANNS.ChapterIII.WeierstrassPolynomialInduction
public import ANNS.ChapterIII.WeierstrassPolynomialSphere
public import ANNS.ChapterIII.WeierstrassPolynomialEvaluation
public import ANNS.ChapterIII.WeierstrassSigns

/-! # Simultaneous triangulation on all of real affine space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift


open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

theorem polynomial_global_base [Finite I] {g : I → Base k → ℝ} (hg : ∀ i, IsRealPolynomial (g i)) :
    ∃ κ : Type, ∃ R : Triangulation (Base k) κ, ∀ j, OnFaces R {x | g j x = 0} := by
  obtain ⟨P,K,i,hP,hK,hs,hi,hr,he⟩ := rational_sphere k
  choose n Q hQ using fun j => (hg j).homogenize
  let F : Option I → Space k → ℝ := fun a => Option.elim a P Q
  have hF : ∀ j, IsRealPolynomial (F j) := by
    rintro (_ | j)
    · exact hP
    exact (hQ j).1
  obtain ⟨D,_,hsub,ι,T,ht⟩ := polynomial_around (Space k) (Option I) F hF K hK
  have hv (x : Base k) : i x ∈ D := hsub (hs (show i x ∈ {u | P u = 0} from
    (show i x ∈ {u | P u = 0} ∩ {u | 0 < u.2} from hr ▸ mem_range_self x).1))
  let V : Set D := {p | 0 < p.val.2}
  have ho : IsOpen V := isOpen_lt continuous_const (continuous_snd.comp continuous_subtypeVal)
  obtain ⟨τ,U,hu⟩ := open_cells T ho
  let e : Base k → V := fun x => ⟨⟨i x,hv x⟩,(he x).1⟩
  have hem : IsEmbedding e := IsEmbedding.of_comp
    ((hi.continuous.subtype_mk hv).subtype_mk (fun x => (he x).1))
    (continuous_subtypeVal.comp continuous_subtypeVal) hi
  have hr' : range e = (Subtype.val : V → D) ⁻¹' {u | F none u.val = 0} := by
    ext x
    change x ∈ range e ↔ P x.val.val = 0
    constructor
    · rintro ⟨y,rfl⟩
      exact (show i y ∈ {u | P u = 0} ∩ {u | 0 < u.2} from hr ▸ mem_range_self y).1
    intro hx
    obtain ⟨y,hy⟩ := (show x.val.val ∈ range i from hr.symm ▸ ⟨hx,x.property⟩)
    exact ⟨y,Subtype.ext (Subtype.ext hy)⟩
  have hf : OnFaces U (range e) := by
    rw [hr']
    exact ⟨(ht none).closed.preimage continuous_subtypeVal,fun sh => (ht none).shared (hu sh)⟩
  obtain ⟨R,hR⟩ := hf.embedded_cells hem
  refine ⟨_,R,fun j => ⟨isClosed_eq (hg j).continuous continuous_const,?_⟩⟩
  intro x y hxy hx
  have eq (u) : F (some j) (e u).val.val = 0 ↔ g j u = 0 := by
    have hv' : i u = ((i u).2 • u,(i u).2) := Prod.ext (he u).2 rfl
    change Q j (i u) = 0 ↔ _
    have ha := (hQ j).2 u (i u).2
    rw [← hv'] at ha
    rw [ha,mul_eq_zero,or_iff_right (pow_ne_zero _ (he u).1.ne')]
  exact (eq y).mp ((ht (some j)).shared (hu (hR hxy)) ((eq x).mpr hx))

variable [FiniteDimensional ℝ E]

theorem polynomial_global [Finite I] {g : I → E → ℝ} (hg : ∀ i, IsRealPolynomial (g i)) :
    ∃ κ : Type, ∃ R : Triangulation E κ, ∀ j, OnFaces R {x | g j x = 0} := by
  let L : Base (Module.finrank ℝ E) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Base])
  obtain ⟨κ,R,hR⟩ := polynomial_global_base (g := fun j x => g j (L x))
    (fun j => (hg j).comp L.toContinuousLinearMap)
  refine ⟨κ,along L.symm.toHomeomorph R,fun j => ?_⟩
  have he : {x | g j x = 0} = L.symm.toHomeomorph ⁻¹' {y | g j (L y) = 0} := by
    ext x
    change g j x = 0 ↔ g j (L (L.symm x)) = 0
    rw [L.apply_symm_apply]
  rw [he]
  exact (hR j).preimage _

theorem polynomial_signs [Finite I] {g : I → E → ℝ} (hg : ∀ i, IsRealPolynomial (g i)) :
    ∃ κ : Type, ∃ R : Triangulation E κ, ∀ {x y}, Shared R x y → ∀ i,
      (g i x < 0 ↔ g i y < 0) ∧ (g i x ≤ 0 ↔ g i y ≤ 0) := by
  obtain ⟨κ,R,hr⟩ := polynomial_global hg
  exact ⟨κ,R,fun {_ _} e i => sign_on_faces (hg i).continuous (hr i) e⟩

/-- No boundedness or regularity condition is imposed on the open domain. -/
theorem polynomial_open [Finite I] {g : I → E → ℝ} (hg : ∀ i, IsRealPolynomial (g i))
    {O : Set E} (ho : IsOpen O) :
    ∃ κ : Type, ∃ R : Triangulation O κ, ∀ {x y}, Shared R x y → ∀ i,
      (g i x.val < 0 ↔ g i y.val < 0) ∧ (g i x.val ≤ 0 ↔ g i y.val ≤ 0) := by
  obtain ⟨κ,R,hr⟩ := polynomial_signs hg
  obtain ⟨ι,T,ht⟩ := open_cells R ho
  exact ⟨ι,T,fun {_ _} e => hr (ht e)⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
