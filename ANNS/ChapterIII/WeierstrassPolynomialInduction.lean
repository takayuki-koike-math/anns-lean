module

public import ANNS.ChapterIII.WeierstrassCompactStack
public import ANNS.ChapterIII.WeierstrassPolynomialProjection
public import ANNS.ChapterIII.WeierstrassPolynomialTests

/-! # Triangulation of mixed polynomial zero sets around every compact set -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift


variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k n d : ℕ} {I : Type} [Finite I]

def PolyAround (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (J : Type) [Finite J] (g : J → E → ℝ), (∀ j, IsRealPolynomial (g j)) →
    ∀ K : Set E, IsCompact K → ∃ D : Set E, IsOpen D ∧ K ⊆ D ∧
      ∃ κ : Type, ∃ R : Triangulation D κ, ∀ j, OnFaces R {x | g j x.val = 0}

theorem PolyAround.complex_tests (h : PolyAround E) {f : I → E → ℂ}
    (hf : ∀ i, IsPolyC (f i)) {K : Set E} (hk : IsCompact K) :
    ∃ D : Set E, IsOpen D ∧ K ⊆ D ∧
      ∃ κ : Type, ∃ R : Triangulation D κ, ∀ i, OnFaces R {x | f i x.val = 0} := by
  obtain ⟨D,ho,hs,κ,R,hr⟩ := h I (fun i x => Complex.normSq (f i x))
    (fun i => (hf i).normSq) K hk
  exact ⟨D,ho,hs,κ,R,fun i => by simpa only [Complex.normSq_eq_zero] using hr i⟩

theorem PolyAround.transfer (h : PolyAround E) (L : E ≃L[ℝ] V) : PolyAround V := by
  intro J _ g hg K hk
  obtain ⟨D,ho,hs,κ,R,hr⟩ := h J (fun j x => g j (L x))
    (fun j => (hg j).comp L.toContinuousLinearMap) _ (hk.image L.symm.continuous)
  let A := L.symm ⁻¹' D
  let e : ↥A ≃ₜ ↥D := L.symm.toHomeomorph.subtype fun _ => Iff.rfl
  refine ⟨A,ho.preimage L.symm.continuous,fun x hx => hs ⟨_,hx,rfl⟩,κ,along e R,?_⟩
  intro i
  have eq : {x : A | g i x.val = 0} = e ⁻¹' {y : D | g i (L y.val) = 0} := by
    ext x
    change g i x.val = 0 ↔ g i (L (L.symm x.val)) = 0
    rw [L.apply_symm_apply]
  rw [eq]
  exact (hr i).preimage e

theorem PolyAround.stack (h : PolyAround (Base k)) {a : Base k → Fin n → ℂ}
    {b : I → Fin d → Base k → ℂ} (ha : ∀ i, IsPolyC (fun x => a x i))
    (hb : ∀ i j, IsPolyC (b i j))
    (hr : ∀ x z, (x,z) ∈ locus a → (x,star z) ∈ locus a)
    {K : Set (Base k)} (hk : IsCompact K) :
    ∃ D : Set (Space k), IsOpen D ∧ K ×ˢ (univ : Set ℝ) ⊆ D ∧
      ∃ κ : Type, ∃ R : Triangulation D κ, ∀ {x y : D}, Shared R x y →
        (x.val.1,(x.val.2 : ℂ)) ∈ locus a →
        ∀ i, cutValue b i x.val.1 (x.val.2 : ℂ) = 0 →
          cutValue b i y.val.1 (y.val.2 : ℂ) = 0 := by
  let F := Sum.elim (test a b) (pairTest a)
  have hf : ∀ t, IsPolyC (F t) := by
    rintro (t | t)
    · exact poly_test ha hb t
    exact poly_pairTest ha t
  obtain ⟨V,hv,hs,ι,T,ht⟩ := h.complex_tests hf hk
  have cc {f : Base k → ℂ} (hc : IsPolyC f) : Continuous f := by
    have e : f = fun x => (↑(f x).re : ℂ) + ↑(f x).im * Complex.I :=
      funext fun x => (Complex.re_add_im _).symm
    rw [e]
    exact (Complex.continuous_ofReal.comp hc.1.continuous).add
      ((Complex.continuous_ofReal.comp hc.2.continuous).mul continuous_const)
  have ca : Continuous (family V a) :=
    continuous_pi fun i => (cc (ha i)).comp continuous_subtypeVal
  have cb : ∀ i j, Continuous (marks V b i j) :=
    fun i j => (cc (hb i j)).comp continuous_subtypeVal
  have hc := (reduce_tests (T := T) (a := a) (b := b) (fun t => ht (.inl t))).2
  have hd := height_data ca cb (fun y => hr y.val) hc (fun t => ht (.inr t))
  obtain ⟨A,hA,hkA,sub,κ,R,hR⟩ := stack_around hv T (height_continuous ca)
    (fun y => heights_monotone _) hd.collisions hk hs isOpen_univ
  refine ⟨_,hA.prod isOpen_univ,fun _ hx => ⟨hkA hx.1,hx.2⟩,κ,R,?_⟩
  intro x y hxy hx j hcut
  let p : V := ⟨x.val.1,sub x.property.1⟩
  let q : V := ⟨y.val.1,sub y.property.1⟩
  have hroot : (p,(x.val.2 : ℂ)) ∈ locus (family V a) := hx
  obtain ⟨i,hi⟩ := height_at_root hroot
  change x.val.2 = height (family V a) i p at hi
  obtain ⟨hpq,he⟩ := hR hxy
  have hi' : y.val.2 = height (family V a) i q := he i hi
  have hval : cutValue (marks V b) j p (x.val.2 : ℂ) = 0 := hcut
  rw [hi] at hroot hval
  rw [hi']
  exact ((hd.onCut i j).shared hpq ⟨hroot,hval⟩).2

theorem poly_step (h : PolyAround (Base k)) : PolyAround (Space k) := by
  intro J _ g hg K hk
  obtain ⟨L,n,d,A,B,ha,hb,hr,hz,hc⟩ := polynomial_projection hg
  let a := fun x i => (A x i : ℂ)
  let b := fun i j y => (B i j y : ℂ)
  obtain ⟨D,ho,hs,κ,T,ht⟩ := h.stack (a := a) (b := b)
    (fun i => IsPolyC.ofReal (ha i)) (fun i j => IsPolyC.ofReal (hb i j))
    hr ((hk.image L.symm.continuous).image continuous_fst)
  let V := L.symm ⁻¹' D
  let e : ↥V ≃ₜ ↥D := L.symm.toHomeomorph.subtype fun _ => Iff.rfl
  have eq (x : V) : L (e x).val = x.val := L.apply_symm_apply x.val
  refine ⟨V,ho.preimage L.symm.continuous,fun x hx =>
    hs ⟨⟨_,⟨_,hx,rfl⟩,rfl⟩,trivial⟩,κ,along e T,fun i => ⟨?_,?_⟩⟩
  · exact isClosed_eq ((hg i).continuous.comp continuous_subtypeVal) continuous_const
  intro x y hxy hx
  change g i x.val = 0 at hx
  change g i y.val = 0
  rw [← eq x] at hx
  rcases hz i (e x).val.1 (e x).val.2 hx with he | hm
  · exact he _
  rw [← eq y]
  exact (hc i _ _).mpr (ht (x := e x) (y := e y) hxy hm i ((hc i _ _).mp hx))

theorem polynomial_around_base (k : ℕ) : PolyAround (Base k) := by
  induction k with
  | zero =>
    intro J _ g _ K _
    obtain ⟨κ,⟨T⟩⟩ := normed_open (isOpen_univ : IsOpen (univ : Set (Base 0)))
    refine ⟨_,isOpen_univ,subset_univ _,κ,T,fun _ => ⟨?_,?_⟩⟩
    · exact Set.Subsingleton.isClosed fun x _ y _ => Subsingleton.elim x y
    intro x y _
    rw [Subsingleton.elim x y]
    exact id
  | succ k ih =>
    exact (poly_step ih).transfer (ContinuousLinearEquiv.ofFinrankEq (by
      simp [Space,Base,Module.finrank_prod]))

theorem polynomial_around (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : PolyAround E :=
  (polynomial_around_base (Module.finrank ℝ E)).transfer
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Base]))

end ANNS.ChapterIII.Triangulations.WeierstrassLift
