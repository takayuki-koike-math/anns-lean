module

public import ANNS.ChapterIII.ChowProjective
public import ANNS.ChapterIII.OkaProperRange
public import ANNS.ChapterIII.ReductionSpace
public import ANNS.ChapterIII.ClosedStalkCriterion
public import ANNS.ChapterIII.ContinuousSectionValues
public import ANNS.ChapterIII.StalkSurjections
public import ANNS.ChapterIII.ComplexModels

/-! # ANNS v1.2, p. 511. The reduced complex structure in the application of Chow's theorem

An embedding of complex spaces is expressed by its topological embedding
and surjections on all local rings. Properness makes its image closed.
For a reduced source the kernel on sections is the entire vanishing ideal
of the image. This gives an isomorphism over the specified target.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 190000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry.Chow

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry Set ComplexTangent ProjectiveAtlas
open scoped Topology Classical LinearAlgebra.Projectivization

variable {X Y : LocRingSpC} {n : ℕ}

/-- Proper holomorphic embedding in locally ringed spaces over ℂ. -/
structure ProperEmbedding (f : X ⟶ Y) : Prop where
  embedding : Topology.IsEmbedding f.val.base
  proper : IsProperMap f.val.base
  surjective : ∀ x, Function.Surjective (f.val.stalkMap x)

theorem presentation_iff (f : X ⟶ Y) :
    ProperEmbedding f ↔ ClosedEmbedding.Presentation f :=
  ⟨fun h ↦ ClosedCriterion.presentation f
    ⟨h.embedding,h.proper.isClosedMap.isClosed_range⟩ h.surjective,
    fun h ↦ ⟨h.closed.isEmbedding,h.closed.isProperMap,ClosedEmbedding.surjective h⟩⟩

/-- A change of presentation of the source preserves the condition on local rings. -/
theorem precompose {T : LocRingSpC} (e : T ≅ X) {f : X ⟶ Y} (h : ProperEmbedding f) :
    ProperEmbedding (e.hom ≫ f) := by
  refine ⟨h.embedding.comp (underlyingHomeo e).isEmbedding,
    h.proper.comp (underlyingHomeo e).isProperMap,fun p ↦ ?_⟩
  exact Cartier.Puncture.comp_surj (f := e.hom) (g := f) p
    (Cartier.Puncture.section_surj e.hom_inv_id p) (h.surjective _)

/-- Reducedness is used for the implication from values to equality of sections. -/
theorem kernel_eq (f : X ⟶ Y) (h : IsComplexSpace X) (r : Reduced X)
    {S : Set Y.space} (e : range f.val.base = S)
    (U : Opens Y.space) (s : Sections Y.space U) :
    f.val.c.app (op U) s = 0 ↔ s ∈ (vanishing Y S).onOpen U := by
  subst S
  rw [vanishing_iff]
  constructor
  · intro a y hy
    obtain ⟨x,hx⟩ := hy
    obtain ⟨y,hy⟩ := y
    change f.val.base x = y at hx
    subst y
    rw [← LocRingSpC.remark_3_95 f (V := U) ⟨x,hy⟩ s,a,map_zero]
  · intro a
    apply ReducedFunctions.ext h r
    intro x
    rw [LocRingSpC.remark_3_95,map_zero]
    exact a _ ⟨x.val,rfl⟩

/-- The reduced subspace with the given image, compatibly with the embedding. -/
theorem identify_image (f : X ⟶ Y) (h : IsComplexSpace X) (r : Reduced X)
    (hf : ProperEmbedding f) {S : Set Y.space} (e : range f.val.base = S) :
    ∃ i : X ≅ (vanishing Y S).object, i.hom ≫ (vanishing Y S).inclusionMap = f :=
  ⟨_, (vanishing Y S).identify_comp ((presentation_iff f).mp hf) (kernel_eq f h r e)⟩

abbrev target (n : ℕ) : LocRingSpC := (standard n).object

theorem target_complex (n : ℕ) : IsComplexSpace (target n) :=
  example_2_31_i (standard_manifold n).1

/-- Homogeneity makes the equations independent of the chosen representative. -/
theorem mem_zeros {k : ℕ} (F : Fin k → Form n)
    (d : ∀ i, ∃ j, (F i).IsHomogeneous j) {v : H (n+1)} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ zeros F ↔ ∀ i, MvPolynomial.eval v (F i) = 0 := by
  constructor
  · rintro ⟨w,hw,e,h⟩ i
    obtain ⟨t,rfl⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp e
    obtain ⟨j,hj⟩ := d i
    rw [hj.eval_smul,h i,mul_zero]
  · intro h
    exact ⟨v,hv,rfl,h⟩

private theorem eval_analytic (p : Form n) (v : H (n+1)) :
    AnalyticAt ℂ (fun w : H (n+1) ↦ MvPolynomial.eval w p) v := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) ↦ ℂ) j).analyticAt _)

open ANNS.Projective in
/-- In every standard chart the dehomogenized polynomials give analytic equations. -/
theorem analytic_zeros {k : ℕ} (F : Fin k → Form n)
    (d : ∀ i, ∃ j, (F i).IsHomogeneous j) :
    AnalyticSubset (target n) (zeros F) := by
  apply (atlas_iff (standard n)).mpr
  let b := ContinuousLinearEquiv.refl ℂ (H (n+1))
  intro x
  obtain ⟨i,hi⟩ := ProjectiveAtlas.cover b x
  let e := frame b i
  let U : Opens (ℙ ℂ (H (n+1))) := ⟨chartDomain (lead e),isOpen_chartDomain _⟩
  let s (j : Fin k) : (standard n).Ring U := Atlas.ofGood (standard n) U
    (fun y ↦ MvPolynomial.eval (normalized (lead e) y) (F j)) fun _ hy ↦
      (Tautological.good_normalized b e hy).postcomp (eval_analytic (F j) _)
  refine ⟨U,hi,k,s,?_⟩
  intro y
  have hy : y.val ∈ chartDomain (lead e) := y.property
  have t := mem_zeros F d (normalized_ne_zero (lead e) y.val hy)
  rw [mk_normalized _ _ hy] at t
  exact t

/-- The full vanishing ideal puts the canonical reduced complex structure
on the zero set, even when the chosen equations themselves have multiplicities. -/
theorem reduced_zeros {k : ℕ} (F : Fin k → Form n)
    (d : ∀ i, ∃ j, (F i).IsHomogeneous j) :
    (vanishing (target n) (zeros F)).support = zeros F ∧
    IsComplexSpace (vanishing (target n) (zeros F)).object ∧
    Reduced (vanishing (target n) (zeros F)).object := by
  have t := Reduction.canonical (target_complex n) (analytic_zeros F d)
  exact ⟨t.1,t.2.1,t.2.2.1⟩

/-- A projective complex space in the terminology on p. 511. -/
def Projective (X : LocRingSpC) : Prop :=
  ∃ (n : ℕ) (f : X ⟶ target n), ProperEmbedding f

/-- Projective algebraicity uses the reduced structure of the zero set.
No irreducibility condition is included. -/
def Algebraic (X : LocRingSpC) : Prop :=
  ∃ (n k : ℕ) (F : Fin k → Form n), (∀ i, ∃ d, (F i).IsHomogeneous d) ∧
    Nonempty (X ≅ (vanishing (target n) (zeros F)).object)

theorem algebraic_image (h : IsComplexSpace X) (r : Reduced X)
    (f : X ⟶ target n) (hf : ProperEmbedding f) :
    ∃ (k : ℕ) (F : Fin k → Form n), (∀ i, ∃ d, (F i).IsHomogeneous d) ∧
      range f.val.base = zeros F ∧ AnalyticSubset (target n) (zeros F) ∧
      IsComplexSpace (vanishing (target n) (zeros F)).object ∧
      Reduced (vanishing (target n) (zeros F)).object ∧
      ∃ e : X ≅ (vanishing (target n) (zeros F)).object,
        e.hom ≫ (vanishing (target n) (zeros F)).inclusionMap = f := by
  have a := analytic_proper_range f h (target_complex n) hf.proper
  obtain ⟨k,F,d,e⟩ := ringed (n := n) a
  have b : AnalyticSubset (target n) (zeros F) := e ▸ a
  have t := Reduction.canonical (target_complex n) b
  exact ⟨k,F,d,e,b,t.2.1,t.2.2.1,identify_image f h r hf e⟩

theorem projective_iff_algebraic (h : IsComplexSpace X) (r : Reduced X) :
    Projective X ↔ Algebraic X := by
  constructor
  · rintro ⟨n,f,hf⟩
    obtain ⟨k,F,d,_,_,_,_,e,_⟩ := algebraic_image h r f hf
    exact ⟨n,k,F,d,⟨e⟩⟩
  · rintro ⟨n,k,F,_,⟨e⟩⟩
    let J := vanishing (target n) (zeros F)
    exact ⟨n,_,precompose e ((presentation_iff J.inclusionMap).mpr J.presentation)⟩

end ANNS.ChapterIII.ComplexGeometry.Chow
