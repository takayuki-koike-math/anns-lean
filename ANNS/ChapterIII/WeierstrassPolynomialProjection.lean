module

public import ANNS.ChapterIII.WeierstrassPolynomialFamily
public import ANNS.ChapterIII.WeierstrassPolynomialLine
public import ANNS.ChapterIII.WeierstrassInduction

/-! # A single monic projection for a finite polynomial arrangement -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {k : ℕ} {I : Type} [Finite I] {g : I → Space k → ℝ}

private theorem product_zero (hg : ∀ i, IsRealPolynomial (g i)) :
    ∃ f : Space k → ℝ, IsRealPolynomial f ∧ (∃ x, f x ≠ 0) ∧
      ∀ i x, g i x = 0 → (∀ y, g i y = 0) ∨ f x = 0 := by
  let _ := Fintype.ofFinite I
  let A := Finset.univ.filter fun i => ¬ ∀ᶠ z in 𝓝 (0 : Space k), g i z = 0
  have good (s : Finset I) (hs : s ⊆ A) :
      ¬ ∀ᶠ x in 𝓝 (0 : Space k), (∏ i ∈ s, g i x) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact fun h => one_ne_zero h.self_of_nhds
    | @insert i s hi ih =>
      have hsub : s ⊆ A := fun j hj => hs (Finset.mem_insert_of_mem hj)
      have ha := (Finset.mem_filter.mp (hs (Finset.mem_insert_self i s))).2
      have hp : IsRealPolynomial (fun x => ∏ j ∈ s, g j x) := IsRealPolynomial.prod s (f := g) fun j _ => hg j
      simp only [Finset.prod_insert hi]
      exact real_germ_mul ((hg i).analyticAt _) (hp.analyticAt _) ha (ih hsub)
  refine ⟨fun x => ∏ i ∈ A, g i x,IsRealPolynomial.prod A (f := g) fun i _ => hg i,?_,?_⟩
  · by_contra! h
    exact good A (Finset.Subset.refl _) (Eventually.of_forall h)
  intro i x hx
  by_cases h : ∀ᶠ z in 𝓝 (0 : Space k), g i z = 0
  · left
    have h' : AnalyticOnNhd ℝ (g i) univ := fun y _ => (hg i).analyticAt y
    have he : g i =ᶠ[𝓝 (0 : Space k)] fun _ => 0 := h
    exact fun y => h'.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ 0) he (mem_univ y)
  exact Or.inr (Finset.prod_eq_zero_iff.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hx⟩)

private theorem vertical {v : Space k} (hv0 : v ≠ 0) :
    ∃ L : Space k ≃L[ℝ] Space k, ∀ (x : Base k) (t : ℝ), L (x,t) = L (x,0) + t • v := by
  let e : (Fin k → ℝ) × ℝ := (0,1)
  have he : e ≠ 0 :=
    fun eq => one_ne_zero (show (1 : ℝ) = 0 from congrArg Prod.snd eq)
  let j := LinearEquiv.toSpanNonzeroSingleton ℝ _ e he
  let l := LinearEquiv.toSpanNonzeroSingleton ℝ _ v hv0
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (j.symm.trans l)
  let L := g.toContinuousLinearEquiv
  have hL : L e = v := by
    have eq := hg (j 1)
    rw [LinearEquiv.trans_apply,j.symm_apply_apply] at eq
    change g e = v
    simpa only [j,l,LinearEquiv.toSpanNonzeroSingleton_apply,one_smul] using eq.symm
  refine ⟨L,?_⟩
  intro x t
  have hh : ((x,t) : Space k) = (x,0) + t • e :=
    Prod.ext (by simp [e]) (by simp [e])
  rw [hh,map_add,map_smul,hL]

theorem polynomial_projection (hg : ∀ i, IsRealPolynomial (g i)) :
    ∃ (L : Space k ≃L[ℝ] Space k) (n d : ℕ)
      (A : Base k → Fin n → ℝ) (B : I → Fin d → Base k → ℝ),
      (∀ i, IsRealPolynomial (fun x => A x i)) ∧ (∀ i j, IsRealPolynomial (B i j)) ∧
      (∀ x z, (x,z) ∈ locus (fun y i => (A y i : ℂ)) →
        (x,star z) ∈ locus (fun y i => (A y i : ℂ))) ∧
      (∀ i x t, g i (L (x,t)) = 0 → (∀ y, g i y = 0) ∨
        (x,(t : ℂ)) ∈ locus (fun y i => (A y i : ℂ))) ∧
      (∀ i x t, g i (L (x,t)) = 0 ↔ cutValue (fun i j y => (B i j y : ℂ)) i x (t : ℂ) = 0) := by
  let _ := Fintype.ofFinite I
  obtain ⟨f,hf,hn,hz⟩ := product_zero hg
  obtain ⟨v,n,c,hv,hc,hp⟩ := poly_direction hf hn
  obtain ⟨L,hl⟩ := vertical hv
  let D : Base k →L[ℝ] Space k := L.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (Base k) ℝ)
  have expand {u : Space k → ℝ} (hu : IsRealPolynomial u) :
      ∃ (P : Base k → Polynomial ℝ) (m : ℕ),
        (∀ x t, (P x).eval t = u (L (x,t))) ∧
        (∀ j, IsRealPolynomial (fun x => (P x).coeff j)) ∧ ∀ x, (P x).natDegree ≤ m := by
    obtain ⟨P,m,h,a,b⟩ := hu.expand_affine D 0 0 v
    refine ⟨P,m,?_,a,b⟩
    intro x t
    rw [h,hl,zero_apply,zero_add,add_zero]
    rfl
  obtain ⟨P,_,he,ha,_⟩ := expand hf
  have hp' (x) := hp (L (x,0)) (P x) (fun t => by rw [he,hl])
  obtain ⟨A,hA,hA',hr⟩ := real_monic_family hc hp' ha
  choose Q m hm using fun i => expand (hg i)
  let d := Finset.univ.sup m + 1
  have hd (i x) : (Q i x).natDegree < d :=
    Nat.lt_succ_of_le (((hm i).2.2 x).trans (Finset.le_sup (f := m) (Finset.mem_univ i)))
  obtain ⟨B,hB,hB'⟩ := real_cut_family hd (fun i => (hm i).2.1)
  refine ⟨L,n,d,A,B,hA,hB,hr,?_,?_⟩
  · intro i x t h
    exact (hz i _ h).imp_right (fun e => (hA' x t).mp ((he x t).trans e))
  intro i x t
  rw [← (hm i).1 x t]
  exact hB' i x t

end ANNS.ChapterIII.Triangulations.WeierstrassLift
