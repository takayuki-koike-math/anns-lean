module

public import ANNS.ChapterIII.WeierstrassRays

/-! # The ambient real plane near a multiple root

The two sides are straightened independently, with the entire central
fiber fixed. The resulting rays and the two axes form a finite family
of linear sign tests in an open subset of the plane.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Topology Metric ANNS.SimplicialStars ANNS.RootContinuity
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {I : Type} {n m l : ℕ}
    {a : Base 1 → Fin n → ℂ} {b : I → Fin n → Base 1 → ℂ}
    {A : Set (Base 1)} {W : Set ℝ}

def wall (m l : ℕ) : Option (Option (Fin m ⊕ Fin l)) → Space 1 →L[ℝ] ℝ :=
  let X := (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ (Base 1) ℝ)
  let Y := ContinuousLinearMap.snd ℝ (Base 1) ℝ
  fun t => match t with
    | none => X
    | some none => Y
    | some (some (.inl i)) => Y - (i.val : ℝ) • X
    | some (some (.inr i)) => Y - (i.val : ℝ) • ((-1 : ℝ) • X)

def place (e : ↥A × ℝ ≃ₜ ↥A × ℝ) (x : ↥A × ℝ) : Space 1 := ((e x).1.val,(e x).2)

theorem placed_open (hA : IsOpen A) (e : ↥A × ℝ ≃ₜ ↥A × ℝ) :
    IsOpenEmbedding (place e) :=
  (hA.isOpenEmbedding_subtypeVal.prodMap (Homeomorph.refl ℝ).isOpenEmbedding).comp e.isOpenEmbedding

theorem fan_membership {e : ↥A × ℝ ≃ₜ ↥A × ℝ} (e1 : ∀ p, (e p).1 = p.1)
    (e0 : ∀ (x : A), x.val 0 = 0 → ∀ t, e (x,t) = (x,t))
    (ep : RaysOn a b 1 m e) (em : RaysOn a b (-1) l e)
    (h0 : a 0 = 0) {x y : ↥A × ℝ}
    (h : SameSigns (wall m l) (fun _ => 0) (place e x) (place e y))
    (hx : (x.1.val,(x.2 : ℂ)) ∈ locus a) :
    (y.1.val,(y.2 : ℂ)) ∈ locus a ∧ ∀ j,
      cutValue b j x.1.val (x.2 : ℂ) = 0 → cutValue b j y.1.val (y.2 : ℂ) = 0 := by
  have he := h none
  change (0 < (e x).1.val 0 + 0 ↔ 0 < (e y).1.val 0 + 0) ∧
    ((e x).1.val 0 + 0 < 0 ↔ (e y).1.val 0 + 0 < 0) at he
  rw [e1,e1,add_zero,add_zero] at he
  rcases lt_trichotomy 0 (x.1.val 0) with hp | hz | hm
  · obtain ⟨i,hi,hu⟩ := ep x.1 x.2 (by simpa only [one_mul] using hp) hx
    apply hu y.1 y.2 (by rw [one_mul]; exact he.1.mp hp)
    have hh := h.zero (some (some (.inl i)))
    change (e x).2 - (i.val : ℝ) * (e x).1.val 0 + 0 = 0 ↔
      (e y).2 - (i.val : ℝ) * (e y).1.val 0 + 0 = 0 at hh
    rw [e1,e1,add_zero,add_zero,sub_eq_zero,sub_eq_zero] at hh
    rw [one_mul] at hi ⊢
    exact hh.mp hi
  · have hz' : y.1.val 0 = 0 := by
      exact le_antisymm (not_lt.mp (he.1.not.mp (by rw [hz]; exact lt_irrefl _)))
        (not_lt.mp (he.2.not.mp (by rw [hz]; exact lt_irrefl _)))
    have zer (u : Base 1) (hu : u 0 = 0) : u = 0 := by
      funext i
      rw [Subsingleton.elim i 0]
      exact hu
    have ht : x.2 = 0 := by
      change (coefficientPolynomial (a x.1.val)).val.eval (x.2 : ℂ) = 0 at hx
      rw [zer _ hz.symm,h0,central_monic,Polynomial.eval_pow,Polynomial.eval_X] at hx
      exact Complex.ofReal_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
    have hh := h.zero (some none)
    change (e (x.1,x.2)).2 + 0 = 0 ↔ (e (y.1,y.2)).2 + 0 = 0 at hh
    rw [e0 _ hz.symm,e0 _ hz',add_zero,add_zero] at hh
    have eq : x = y := Prod.ext (Subtype.ext ((zer _ hz.symm).trans (zer _ hz').symm))
      (ht.trans (hh.mp ht).symm)
    subst y
    exact ⟨hx,fun _ ht' => ht'⟩
  obtain ⟨i,hi,hu⟩ := em x.1 x.2 (by simpa using hm) hx
  apply hu y.1 y.2 (by simpa using he.2.mp hm)
  have hh := h.zero (some (some (.inr i)))
  change (e x).2 - (i.val : ℝ) * ((-1 : ℝ) * (e x).1.val 0) + 0 = 0 ↔
    (e y).2 - (i.val : ℝ) * ((-1 : ℝ) * (e y).1.val 0) + 0 = 0 at hh
  rw [e1,e1,add_zero,add_zero,sub_eq_zero,sub_eq_zero] at hh
  exact hh.mp hi

theorem RaysOn.congr_side {s : ℝ} {e d : ↥A × ℝ ≃ₜ ↥A × ℝ} (h : RaysOn a b s m e)
    (hd : ∀ x : A, 0 < s * x.val 0 → ∀ t, d (x,t) = e (x,t)) :
    RaysOn a b s m d := by
  intro x t hx hf
  obtain ⟨i,hi,hu⟩ := h x t hx hf
  rw [hd x hx]
  exact ⟨i,hi,fun y w hy hw => hu y w hy (by rwa [hd y hy] at hw)⟩

theorem fan_pair {e d : ↥A × ℝ ≃ₜ ↥A × ℝ}
    (e1 : ∀ p, (e p).1 = p.1) (d1 : ∀ p, (d p).1 = p.1)
    (e0 : ∀ x : A, 1 * x.val 0 ≤ 0 → ∀ t, e (x,t) = (x,t))
    (d0 : ∀ x : A, -1 * x.val 0 ≤ 0 → ∀ t, d (x,t) = (x,t))
    (ep : RaysOn a b 1 m e) (em : RaysOn a b (-1) l d) (h0 : a 0 = 0)
    {x y : ↥A × ℝ}
    (h : SameSigns (wall m l) (fun _ => 0) (place (e.trans d) x) (place (e.trans d) y))
    (hx : (x.1.val,(x.2 : ℂ)) ∈ locus a) :
    (y.1.val,(y.2 : ℂ)) ∈ locus a ∧ ∀ j,
      cutValue b j x.1.val (x.2 : ℂ) = 0 → cutValue b j y.1.val (y.2 : ℂ) = 0 := by
  refine fan_membership (e := e.trans d) (fun p => (d1 _).trans (e1 p))
    ?_ (ep.congr_side ?_) (em.congr_side ?_) h0 h hx
  · intro u hu t
    change d (e (u,t)) = _
    rw [e0 u (by simp [hu]),d0 u (by simp [hu])]
  · intro u hu t
    change d (e (u,t)) = _
    apply d0 (e (u,t)).1
    rw [e1]
    change -1 * u.val 0 ≤ 0
    linarith
  · intro u hu t
    change d (e (u,t)) = _
    rw [e0 u (by linarith)]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
