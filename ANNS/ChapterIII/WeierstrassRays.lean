module

public import ANNS.ChapterIII.WeierstrassPunctured
public import ANNS.ChapterIII.WeierstrassOrdered
public import ANNS.ChapterIII.WeierstrassStraighten

/-! # Straightening one side of a multiple real root

Extend each ordered root graph by zero across the central fiber. At the
center all complex roots tend to zero, including any real ones that
disappear on the opposite side.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Filter Topology Metric ANNS.SimplicialStars ANNS.RootContinuity
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {I : Type} {n : ℕ} {r s : ℝ}
    {f : Space 1 → ℝ} {g : I → Space 1 → ℝ} {U : Set (Base 1)} {W : Set ℝ}
    {a : Base 1 → Fin n → ℂ} {b : I → Fin n → Base 1 → ℂ}

def extendSide {A : Set (Base 1)} (s : ℝ) (u : side A s → ℝ) (x : A) :=
  if h : 0 < s * x.val 0 then u ⟨x.val,x.property,h⟩ else 0

theorem continuous_extendSide {A : Set (Base 1)} (hs : s = 1 ∨ s = -1)
    (ha : ContinuousAt a 0) (h0 : a 0 = 0)
    {u : side A s → ℝ} (hu : Continuous u)
    (hm : ∀ y, (y.val,(u y : ℂ)) ∈ locus a) :
    Continuous (extendSide s u) := by
  have hc : Continuous (fun x : A => s * x.val 0) :=
    continuous_const.mul ((continuous_apply _).comp continuous_subtypeVal)
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy (s * x.val 0) 0 with h | h | h
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with y hy
    symm
    rw [extendSide,dite_eq_right (not_lt_of_ge (le_of_lt hy))]
  · have hx : x.val = 0 := by
      funext i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      exact (mul_eq_zero.mp h).resolve_left (by rcases hs with rfl | rfl <;> norm_num)
    have ht : Tendsto (Subtype.val : A → Base 1) (𝓝 x) (𝓝 0) := hx ▸ continuous_subtypeVal.tendsto x
    change Tendsto _ _ (𝓝 (extendSide s u x))
    rw [show extendSide s u x = 0 from dite_eq_right (not_lt_of_ge h.le)]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hbase : ∀ z, (coefficientPolynomial (a 0)).val.eval z = 0 → z ∈ ball (0 : ℂ) ε := by
      intro z hz
      rw [h0,central_monic,Polynomial.eval_pow,Polynomial.eval_X] at hz
      rw [eq_zero_of_pow_eq_zero hz]
      exact mem_ball_self hε
    filter_upwards [ht.eventually (roots_near ha isOpen_ball hbase)] with y hy
    rw [dist_zero_right,extendSide]
    split
    · next hp =>
        have hi := hy _ (hm ⟨y.val,y.property,hp⟩)
        simpa only [mem_ball,dist_zero_right,Complex.norm_real] using hi
    · simpa only [norm_zero] using hε
  let O := {y : A | 0 < s * y.val 0}
  let v (y : O) : side A s := ⟨y.val.val,y.val.property,y.property⟩
  have hv : Continuous v := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have hcu : ContinuousOn (extendSide s u) O := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (hu.comp hv).congr
    intro y
    change u (v y) = extendSide s u y.val
    rw [extendSide,dite_eq_left (show 0 < s * y.val.val 0 from y.property)]
  exact hcu.continuousAt ((isOpen_lt continuous_const hc).mem_nhds h)

/-- On this side of the origin each marked point lies on a ray and every
other point on the same ray belongs to the same marked set. -/
def RaysOn {A : Set (Base 1)} (a : Base 1 → Fin n → ℂ) (b : I → Fin n → Base 1 → ℂ)
    (s : ℝ) (m : ℕ) (e : ↥A × ℝ ≃ₜ ↥A × ℝ) : Prop :=
  ∀ (x : A) (t : ℝ), 0 < s * x.val 0 → (x.val,(t : ℂ)) ∈ locus a →
    ∃ i : Fin m, (e (x,t)).2 = (i.val : ℝ) * (s * x.val 0) ∧
      ∀ (y : A) (w : ℝ), 0 < s * y.val 0 → (e (y,w)).2 = (i.val : ℝ) * (s * y.val 0) →
        (y.val,(w : ℂ)) ∈ locus a ∧ ∀ j, cutValue b j x.val (t : ℂ) = 0 →
          cutValue b j y.val (w : ℂ) = 0

theorem RealWindow.one_side (h : RealWindow f g U W a b)
    (hr : 0 < r) (hu : ball 0 r ⊆ U) (ht : UniformTests a b (ball 0 r))
    (hs : s = 1 ∨ s = -1) :
    let A := ball (0 : Base 1) r
    ∃ (m : ℕ) (e : ↥A × ℝ ≃ₜ ↥A × ℝ), (∀ p, (e p).1 = p.1) ∧
      (∀ (x : A), s * x.val 0 ≤ 0 → ∀ t, e (x,t) = (x,t)) ∧ RaysOn a b s m e := by
  intro A
  let Z := side A s
  let : ContractibleSpace Z := side_contractible hr hs
  let : LocallyPathConnectedSpace Z := (side_open isOpen_ball s).locallyPathConnectedSpace
  have hsub (y : Z) : y.val ∈ U := hu y.property.1
  have hn (y : Z) : y.val ≠ 0 := by
    have hh : 0 < s * y.val 0 := y.property.2
    intro hy
    simp [hy] at hh
  have htest (y z : Z) (t : Option I × Fin (n+1)) :
      test (family Z a) (marks Z b) t y = 0 ↔ test (family Z a) (marks Z b) t z = 0 := by
    rcases t with ⟨_ | i,l⟩
    · exact ht _ y.property.1 (hn y) _ z.property.1 (hn z) (none,l)
    · exact ht _ y.property.1 (hn y) _ z.property.1 (hn z) (some i,l)
  have hc (y z : Z) := counts_of_tests _ _ y z (htest y z)
  have ha : Continuous (family Z a) :=
    continuous_pi fun i => continuous_iff_continuousAt.mpr fun y =>
      (h.coeff i _ (hsub y)).continuousAt.comp continuous_subtypeVal.continuousAt
  have hb : ∀ i j, Continuous (marks Z b i j) :=
    fun i j => continuous_iff_continuousAt.mpr fun y =>
      (h.rest i j _ (hsub y)).continuousAt.comp continuous_subtypeVal.continuousAt
  obtain ⟨m,u,hc',hs',hu',hm⟩ := ordered_roots ha hb
    (fun y z hy => h.reflect ⟨y.val,hsub y⟩ z hy) (fun y z => (hc y z).1)
    (fun i y z => (hc y z).2 i)
  let v (i : Fin m) := extendSide s (u i)
  have hcv (i : Fin m) : Continuous (v i) :=
    continuous_extendSide hs (continuousAt_pi.mpr fun j => (h.coeff j 0 h.center).continuousAt)
      h.origin (hc' i) fun y => (hu' y _).mpr ⟨i,rfl⟩
  let l (x : A) := max (s * x.val 0) 0
  have hl : Continuous l :=
    (continuous_const.mul ((continuous_apply _).comp continuous_subtypeVal)).max continuous_const
  have hv0 : ∀ x : A, l x = 0 → ∀ i, v i x = 0 := by
    intro x hx i
    have hx' : s * x.val 0 ≤ 0 := (le_max_left _ _).trans hx.le
    exact dite_eq_right (not_lt.mpr hx')
  have hsv : ∀ x : A, 0 < l x → StrictMono (fun i => v i x) := by
    intro x hx
    have he : 0 < s * x.val 0 := (lt_max_iff.mp hx).resolve_right (lt_irrefl _)
    simp only [v,extendSide,dite_eq_left he]
    exact hs' ⟨x.val,x.property,he⟩
  obtain ⟨e,ee,e0,ev⟩ := straighten hl (fun _ => le_max_right _ _) hcv hv0 hsv
  refine ⟨m,e,ee,fun x hx => e0 x (max_eq_right hx),?_⟩
  intro x t hx hxt
  let p : Z := ⟨x.val,x.property,hx⟩
  obtain ⟨i,hi⟩ := (hu' p t).mp hxt
  have evi (x : A) (hx : 0 < s * x.val 0) :
      e (x,u i ⟨x.val,x.property,hx⟩) = (x,(i.val : ℝ) * (s * x.val 0)) := by
    simpa only [v,extendSide,dite_eq_left hx,l,max_eq_left hx.le] using ev x i
  refine ⟨i,?_,?_⟩
  · rw [← hi]; exact congrArg Prod.snd (evi x hx)
  intro y w hy hyw
  let q : Z := ⟨y.val,y.property,hy⟩
  have ey : e (y,w) = e (y,u i q) :=
    (show e (y,w) = (y,(i.val : ℝ) * (s * y.val 0)) from Prod.ext (ee (y,w)) hyw).trans (evi y hy).symm
  have hw : w = u i q := congrArg Prod.snd (e.injective ey)
  rw [hw,← hi]
  exact ⟨(hu' q _).mpr ⟨i,rfl⟩,fun j => hm i j p q⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
