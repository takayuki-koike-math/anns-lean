module

public import Oka.FiniteAlgebra

/-! Lift local-ring polynomials to analytic representatives and specialize divisibility. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}
open HolGerm Weak
variable {t : V → ℂ} {n : ℕ} {c : Fin (n+1) → B → ℂ}

abbrev APoly (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] :=
  Polynomial (analyticRing (0 : B))

def origin : analyticRing (0 : B) →+* HolGerm B where
  toFun u := ofFun u.val u.property
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem poly_surj : Function.Surjective (Polynomial.map (origin (B := B))) :=
  Polynomial.map_surjective _ (fun u => ⟨⟨u.representative,u.representative_analytic⟩,ofFun_rep u⟩)

theorem form_lift {P : (HolGerm B)[X]} (hm : P.Monic) :
    ∃ (c : Fin (P.natDegree+1) → B → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) 0),
      (∀ x, c (Fin.last P.natDegree) x = 1) ∧ (form c hc).map origin = P := by
  obtain ⟨b,hb,hg,ht⟩ := coeff_lift hm
  refine ⟨b,hb,ht,?_⟩
  ext j
  rw [coeff_map,form]
  by_cases hj : j < P.natDegree+1
  · rw [ofFn_coeff_eq_val_of_lt _ hj]
    exact congrArg Subtype.val (hg ⟨j,hj⟩)
  · rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hj),map_zero,coeff_eq_zero_of_natDegree_lt
      (by omega : P.natDegree < j)]

theorem poly_eq_near {P Q : APoly B} (he : P.map origin = Q.map origin) :
    ∀ᶠ x in 𝓝 (0 : B), P.map (atPoint 0 x) = Q.map (atPoint 0 x) := by
  let m := max P.natDegree Q.natDegree
  have h (i : Fin (m+1)) :
      ∀ᶠ x in 𝓝 (0 : B), atPoint 0 x (P.coeff i.val) = atPoint 0 x (Q.coeff i.val) := by
    have e := congrArg (fun p => p.coeff i.val) he
    simp only [coeff_map] at e
    exact Germ.coe_eq.mp (congrArg Subtype.val e)
  filter_upwards [Filter.eventually_all.mpr h] with x hx
  apply (Polynomial.ext_iff_natDegree_le (n := m) (natDegree_map_le.trans (le_max_left _ _))
    (natDegree_map_le.trans (le_max_right _ _))).mpr
  intro i hi
  rw [coeff_map,coeff_map]
  exact hx ⟨i,Nat.lt_succ_of_le hi⟩

theorem poly_dvd_near {P Q : APoly B} (he : P.map origin ∣ Q.map origin) :
    ∀ᶠ x in 𝓝 (0 : B), P.map (atPoint 0 x) ∣ Q.map (atPoint 0 x) := by
  obtain ⟨R,hR⟩ := he
  obtain ⟨A,rfl⟩ := poly_surj R
  have e : Q.map origin = (P*A).map origin := by rw [Polynomial.map_mul,hR]
  filter_upwards [poly_eq_near e] with x hx
  rw [hx,Polynomial.map_mul]
  exact dvd_mul_right _ _

theorem branch_germ (hc : ∀ i, AnalyticAt ℂ (c i) 0) :
    ofFun (branch c) (branch_analytic hc) =
      resultant ((form c hc).map origin) (derivative ((form c hc).map origin)) n (n-1) := by
  rw [derivative_map,resultant_map_map]
  exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun x => (branch_map hc x).symm))

def graph (π : V → B) (t : V → ℂ) (z : V) := (π z,t z)

def evaluate (P : APoly B) (w : B × ℂ) := (P.map (atPoint 0 w.1)).eval w.2

theorem evaluate_family (hc : ∀ i, AnalyticAt ℂ (c i) 0) :
    evaluate (form c hc) = polynomialFamily c := by
  funext z
  rw [evaluate,form_map]
  rfl

theorem Dominant.graph_hol (h : Dominant π Z a) (ht : AnalyticAt ℂ t a) :
    AnalyticAt ℂ (graph π t) a := h.hol.prod ht

theorem Dominant.evaluate_hol (h : Dominant π Z a) (ht : AnalyticAt ℂ t a) (P : APoly B) :
    AnalyticAt ℂ (evaluate P ∘ graph π t) a :=
  (mapped_analytic P (t a)).comp_of_eq (h.graph_hol ht) (Prod.ext h.center rfl)

theorem Dominant.evaluate_germ (h : Dominant π Z a) (ht : AnalyticAt ℂ t a) (P : APoly B) :
    residue Z a (germAt _ a (h.evaluate_hol ht P)) =
      (P.map origin).eval₂ h.induced (residue Z a (germAt t a ht)) := by
  let s := fun (i : Fin (P.natDegree+1)) (z : V) =>
    atPoint 0 (π z) (P.coeff i.val) * t z ^ i.val
  have hs (i) : AnalyticAt ℂ (s i) a :=
    ((show AnalyticAt ℂ (P.coeff i.val).val 0 from (P.coeff i.val).property).comp_of_eq
      h.hol h.center).mul (ht.pow _)
  have hsum : AnalyticAt ℂ (fun z => ∑ i, s i z) a := analytic_sum _ _ (fun i _ => hs i)
  have he : evaluate P ∘ graph π t =ᶠ[𝓝 a] (fun z => ∑ i, s i z) := by
    refine Eventually.of_forall (fun z => ?_)
    rw [Function.comp_apply,evaluate,eval_map,poly_sum]
    rfl
  rw [germAt_congr _ hsum he,germAt_sum s a hs hsum,map_sum,eval₂_map,poly_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RingHom.comp_apply,show origin (P.coeff i.val) =
    ofFun (P.coeff i.val).val (P.coeff i.val).property from rfl,h.induced_fun,← map_pow,← map_mul]
  rfl

theorem Dominant.family_zero (h : Dominant π Z a) (ht : AnalyticAt ℂ t a)
    (hc : ∀ i, AnalyticAt ℂ (c i) 0) :
    ((form c hc).map origin).eval₂ h.induced (residue Z a (germAt t a ht)) = 0 ↔
      ∀ᶠ z in 𝓝 a, z ∈ Z → graph π t z ∈ hypersurface c := by
  rw [← h.evaluate_germ ht (form c hc),residue_zero,evaluate_family]
  rfl

theorem Dominant.scalar_rep (h : Dominant π Z a) (ht : AnalyticAt ℂ t a)
    (hf : AnalyticAt ℂ f a) {d : HolGerm B} {Q : (HolGerm B)[X]}
    (he : h.induced d * residue Z a (germAt f a hf) =
      Q.eval₂ h.induced (residue Z a (germAt t a ht))) :
    ∃ A : B × ℂ → ℂ, AnalyticAt ℂ A (0,t a) ∧
      ∀ᶠ z in 𝓝 a, z ∈ Z → d.representative (π z) * f z = A (graph π t z) := by
  obtain ⟨P,rfl⟩ := poly_surj Q
  rw [← h.evaluate_germ ht P,h.rep,← map_mul] at he
  exact ⟨evaluate P,mapped_analytic P _,
    (residue_eq ((d.representative_analytic.comp_of_eq h.hol h.center).mul hf)
      (h.evaluate_hol ht P)).mp he⟩

end Oka.Third
