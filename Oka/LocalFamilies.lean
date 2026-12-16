module

public import Oka.DisjointSections

/-! Families of tuples stable under restriction and gluing. Generators on an entire finite fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat (TopCat.of X)} {S : TopCat.Sheaf RingCat (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D A B : Opens X} {M : SheafOfModules R}

structure Family (M : SheafOfModules R) (D : Opens X) (I : Type) where
  ok : ∀ {A : Opens X}, A ≤ D → (I → Sec M A) → Prop
  zero : ∀ {A : Opens X} (i : A ≤ D), ok i (fun _ => 0)
  scale : ∀ {A : Opens X} {i : A ≤ D} {s : I → Sec M A} (b : Coeff R A), ok i s →
    ok i (fun u => b • s u)
  cut : ∀ {A B : Opens X} {i : A ≤ D} {s : I → Sec M A}, ok i s → ∀ j : B ≤ A,
    ok (j.trans i) (fun u => rst M j (s u))
  local_ok : ∀ {A : Opens X} (i : A ≤ D) (s : I → Sec M A) {L : Type}
    (B : L → Opens X) (j : ∀ l, B l ≤ A), (∀ x ∈ A, ∃ l, x ∈ B l) →
    (∀ l, ok ((j l).trans i) (fun u => rst M (j l) (s u))) → ok i s

variable (P : Family M D I)

/-- Every solution can be written locally as a linear combination of G. -/
def BasisOn (i : A ≤ D) [Fintype L] (G : L → I → Sec M A) : Prop :=
  (∀ l, P.ok i (G l)) ∧ ∀ (B : Opens X) (j : B ≤ A) (s : I → Sec M B),
    P.ok (j.trans i) s → ∀ x ∈ B, ∃ (C : Opens X) (k : C ≤ B), x ∈ C ∧
      ∃ b : L → Coeff R C, ∀ u, (∑ l, b l • rst M (k.trans j) (G l u)) = rst M k (s u)

def Family.Finite : Prop := ∀ x ∈ D, ∃ (A : Opens X) (i : A ≤ D) (_ : x ∈ A)
    (L : Type) (_ : Fintype L) (G : L → I → Sec M A), BasisOn P i G

theorem extend_one (i : A ≤ D) (B : L → Opens X) (j : ∀ l, B l ≤ A)
    (cov : ∀ x ∈ A, ∃ l, x ∈ B l) (hd : ∀ l k x, x ∈ B l → x ∈ B k → l = k)
    (k : L) (s : I → Sec M (B k)) (hs : P.ok ((j k).trans i) s) :
    ∃ t : I → Sec M A, P.ok i t ∧ ∀ u, rst M (j k) (t u) = s u := by
  let g (l : L) (u : I) : Sec M (B l) := if h : k = l then h ▸ s u else 0
  choose t ht using fun u => glue M j cov hd (fun l => g l u)
  refine ⟨t,P.local_ok i t B j cov ?_,fun u => (ht u k).trans (by simp [g])⟩
  intro l
  simp only [ht]
  by_cases he : k = l
  · subst l
    simpa [g] using hs
  · simpa [g,he] using P.zero ((j l).trans i)

variable [T2Space X]

theorem fibre_basis (P : Family M (pre f U) I) (hP : P.Finite) (h : FiniteOver f)
    {p : Y} (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U) (_ : p ∈ V) (L : Type) (_ : Fintype L)
      (G : L → I → Sec M (pre f V)), BasisOn P (pre_le f i) G := by
  let : Fintype (Fiber f p) := (h.finite p).fintype
  choose D i hx L fl G hG using fun x : Fiber f p => hP x.val
    (show x.val ∈ pre f U by change f x.val ∈ U; rw [x.property]; exact hp)
  obtain ⟨V,j,hpV,A,hA,hV,hc,hd⟩ := h.shrink hp D hx
  let J := Σ x, L x
  choose H hH he using fun l : J => extend_one P (pre_le f j) A hV hc hd l.1 _
    (P.cut ((hG l.1).1 l.2) (hA l.1))
  refine ⟨V,j,hpV,J,inferInstance,H,hH,?_⟩
  intro W r s hs z hz
  obtain ⟨x,hx⟩ := hc z (r hz)
  let T := W ⊓ A x
  have hj : T ≤ W := inf_le_left
  have hk : T ≤ A x := inf_le_right
  obtain ⟨Q,q,hzQ,b,hb⟩ := (hG x).2 T (hk.trans (hA x)) _ (P.cut hs hj) z ⟨hz,hx⟩
  let a (l : J) : Coeff R Q := if e : l.1 = x then b (e ▸ l.2) else 0
  refine ⟨Q,q.trans hj,hzQ,a,?_⟩
  intro u
  change (∑ l : Σ y, L y, a l • rst M _ (H l u)) = _
  rw [Fintype.sum_sigma,Finset.sum_eq_single x]
  · have eq (l : L x) : rst M ((q.trans hj).trans r) (H ⟨x,l⟩ u) =
        rst M (q.trans (hk.trans (hA x))) (G x l u) := by
      have e := congrArg (rst M (q.trans hk)) (he ⟨x,l⟩ u)
      simpa only [rst_rst] using e
    simpa only [a,dite_eq_left rfl,eq,rst_rst] using hb u
  · intro y _ hne
    simp [a,hne]
  · simp

/-- Local coefficients near individual points of a fibre can be chosen
simultaneously over the inverse image of a smaller open neighbourhood. -/
theorem fibre_combination (h : FiniteOver f) (P : Family M (pre f U) I)
    {i : V ≤ U} [Fintype L] {G : L → I → Sec M (pre f V)}
    (hG : BasisOn P (pre_le f i) G) (j : W ≤ V) (s : I → Sec M (pre f W))
    (hs : P.ok (pre_le f (j.trans i)) s) {q : Y} (hq : q ∈ W) :
    ∃ (T : Opens Y) (r : T ≤ W), q ∈ T ∧
      ∃ b : L → Coeff R (pre f T), ∀ u,
        (∑ l, b l • rst M (pre_le f (r.trans j)) (G l u)) = rst M (pre_le f r) (s u) := by
  choose D k hx a ha using fun x : Fiber f q => hG.2 _ (pre_le f j) s hs x
    (show x.val ∈ pre f W by change f x.val ∈ W; rw [x.property]; exact hq)
  obtain ⟨T,r,hqT,A,hA,hT,hc,hd⟩ := h.shrink hq D hx
  choose b hb using fun l => glue (SheafOfModules.unit R) hT hc hd
    (fun x => ρ R (hA x) (a x l))
  refine ⟨T,r,hqT,b,?_⟩
  intro u
  apply local_eq M hT hc
  intro x
  have he (l) : ρ R (hT x) (b l) = ρ R (hA x) (a x l) := hb l x
  have hh := congrArg (rst M (hA x)) (ha x u)
  simpa only [rst_sum,rst_smul,rst_rst,he] using hh

end Oka.Transfer
