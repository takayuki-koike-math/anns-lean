module

public import Oka.MonicFibre

/-! Simultaneous interpolation of analytic representatives on a finite fibre, including collisions. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second Metric HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

variable {n : ℕ} {c : Fin (n+1) → V → ℂ} {p : V}

theorem one_branch (q : V × ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) q.1)
    (ht : ∀ x, c (Fin.last n) x = 1) (f : V × ℂ → ℂ) (hf : AnalyticAt ℂ f q) :
    ∃ r : Fin (n+1) → V → ℂ, (∀ i, AnalyticAt ℂ (r i) q.1) ∧
      (∀ᶠ z in 𝓝 q, polynomialFamily c z = 0 → polynomialFamily r z = f z) ∧
      ∀ w : ℂ, w ≠ q.2 → ∀ᶠ z in 𝓝 (q.1,w),
        polynomialFamily c z = 0 → polynomialFamily r z = 0 := by
  obtain ⟨D, H, hD, hD0, ⟨u, hu⟩, hdeg, hp⟩ := fibre_factor (q := q) hc ht
  obtain ⟨s, hs, a, he⟩ := distinguished_division D hD hD0
    (germAt f q hf * (↑(u⁻¹) : HolGerm (V × ℂ)))
  have hs' : s.natDegree ≤ D.natDegree := natDegree_le_iff_degree_le.mpr hs.le
  have hN := (natDegree_mul_le (p := s) (q := H)).trans
    ((Nat.add_le_add_right hs' H.natDegree).trans hdeg.le)
  obtain ⟨r, hr, hR⟩ := realize hN q
  obtain ⟨b, hb, hb'⟩ := exists_germAt_representative a q
  have hP := extend_product (P := family c) (polynomialFamily_analytic c q hc) D H hp
  have hS := extend_product (P := family r) (polynomialFamily_analytic r q hr) s H hR
  refine ⟨r, hr, ?_, ?_⟩
  · have hfg : germAt f q hf = polynomial (s * H) + polynomial (D * H) * a := by
      have h := congrArg (fun t => t * polynomial H) he
      rw [mul_assoc, ← hu, Units.inv_mul, mul_one, hu] at h
      rw [h, map_mul, map_mul]
      ring
    have hnear : f =ᶠ[𝓝 q] fun z => polynomialFamily r z + polynomialFamily c z * b z := by
      apply (germAt_eq_iff hf ((polynomialFamily_analytic r q hr).add
        ((polynomialFamily_analytic c q hc).mul hb))).mp
      change germAt f q hf = germAt (polynomialFamily r) q (polynomialFamily_analytic r q hr) +
        germAt (polynomialFamily c) q (polynomialFamily_analytic c q hc) * germAt b q hb
      rw [hp, hR, hb', hfg]
    filter_upwards [hnear] with z hz hcz
    simp only [hz, hcz, zero_mul, add_zero]
  · intro w hw
    have hnp := roots_near q D hD hD0 (show ∀ᶠ z in 𝓝 q, z.2 ∈ (closedBall w
      (dist q.2 w / 2))ᶜ from continuous_snd.continuousAt.preimage_mem_nhds
        (isClosed_closedBall.isOpen_compl.mem_nhds (by
          rw [mem_compl_iff, mem_closedBall]
          exact not_le.mpr (half_lt_self (dist_pos.mpr hw.symm)))))
    have hf' : Tendsto Prod.fst (𝓝 (q.1,w)) (𝓝 q.1) := continuous_fst.continuousAt
    have hs' : Tendsto Prod.snd (𝓝 (q.1,w)) (𝓝 w) := continuous_snd.continuousAt
    filter_upwards [hf'.eventually hP, hf'.eventually hS, hf'.eventually hnp,
      hs'.eventually (closedBall_mem_nhds w (half_pos (dist_pos.mpr hw.symm)))]
      with z hpx hsx hdx hwz hcz
    change (family c z.1).eval z.2 = 0 at hcz
    change (family r z.1).eval z.2 = 0
    rw [hpx, eval_mul, mul_eq_zero] at hcz
    rw [hsx, eval_mul, hcz.resolve_left (fun h => hdx _ h hwz), mul_zero]

/-- Independent analytic germs at a finite set of points, with one common polynomial. -/
theorem interpolate_germs (hc : ∀ i, AnalyticAt ℂ (c i) p) (ht : ∀ x, c (Fin.last n) x = 1)
    (S : Set ℂ) (hs : S.Finite) (g : ℂ → V × ℂ → ℂ) (hg : ∀ y ∈ S, AnalyticAt ℂ (g y) (p,y)) :
    ∃ r : Fin (n+1) → V → ℂ, (∀ i, AnalyticAt ℂ (r i) p) ∧
      ∀ y ∈ S, ∀ᶠ z in 𝓝 (p,y), polynomialFamily c z = 0 → polynomialFamily r z = g y z := by
  let : Fintype S := hs.fintype
  choose a ha h1 h2 using fun y : S => one_branch (p,y.val) hc ht (g y) (hg y y.property)
  let r := fun i x => ∑ y : S, a y i x
  refine ⟨r, fun i => analytic_sum _ (fun y x => a y i x) (fun y _ => ha y i), ?_⟩
  intro y hy
  let w : S := ⟨y, hy⟩
  have ha' : ∀ᶠ z in 𝓝 (p,y), ∀ t : S, t ≠ w → polynomialFamily c z = 0 →
      polynomialFamily (a t) z = 0 := by
    apply Filter.eventually_all.mpr
    intro t
    by_cases h : t = w
    · simp [h]
    · exact (h2 t y (fun e => h (Subtype.ext e.symm))).mono (fun _ hz _ => hz)
  filter_upwards [ha', h1 w] with z hz hw hc'
  have e : polynomialFamily r z = ∑ t : S, polynomialFamily (a t) z := by
    simp only [r, polynomialFamily_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e, Fintype.sum_eq_single w (fun t ht => hz t ht hc'), hw hc']

/-- No agreement among the chosen ambient representatives away from Z is needed. -/
theorem interpolate (hc : ∀ i, AnalyticAt ℂ (c i) p) (ht : ∀ x, c (Fin.last n) x = 1)
    (Z : Set (V × ℂ)) (f : V × ℂ → ℂ)
    (hf : ∀ y, polynomialFamily c (p,y) = 0 → ∃ g : V × ℂ → ℂ, AnalyticAt ℂ g (p,y) ∧
      ∀ᶠ z in 𝓝 (p,y), z ∈ Z → g z = f z) :
    ∃ r : Fin (n+1) → V → ℂ, (∀ i, AnalyticAt ℂ (r i) p) ∧
      ∀ᶠ x in 𝓝 p, ∀ y, polynomialFamily c (x,y) = 0 → (x,y) ∈ Z →
        polynomialFamily r (x,y) = f (x,y) := by
  let S := {y | polynomialFamily c (p,y) = 0}
  choose! g hg hge using hf
  obtain ⟨r, hr, he⟩ := interpolate_germs hc ht S (finite_roots ht p) g hg
  refine ⟨r,hr,?_⟩
  have h := all_roots_near hc ht
    (B := fun z => polynomialFamily c z = 0 → z ∈ Z → polynomialFamily r z = f z) (by
      intro y hy
      filter_upwards [he y hy, hge y hy] with z hz hgz hc' hZ
      exact (hz hc').trans (hgz hZ))
  exact h.mono fun _ hx y hy => hx y hy hy

end Oka.FiniteMap
