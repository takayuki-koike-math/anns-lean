module

public import Oka.ScalarSum
public import Oka.Runge

/-! All positive cohomology groups for ideals generated near each compact brick. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W : Opens D} {F : AbSheaf D}


variable {Z : Set V} {f d : V → ℂ}

def Vanish (Z : Set V) (f : V → ℂ) (x : V) := ∀ᶠ y in 𝓝 x, y ∈ Z → f y = 0

def Generates (Z K : Set V) (d : V → ℂ) : Prop :=
  AnalyticOnNhd ℂ d K ∧ (∀ x ∈ K, Vanish Z d x) ∧
    ∀ (A : Set V), A ⊆ K → ∀ f : V → ℂ, AnalyticOnNhd ℂ f A →
      (∀ x ∈ A, Vanish Z f x) →
      ∃ b : V → ℂ, AnalyticOnNhd ℂ b A ∧ ∀ x ∈ A, ∀ᶠ y in 𝓝 x, f y = d y * b y

def PrincipalBricks (R : Axes V) (D : Opens V) (Z : Set V) :=
  ∀ {K : Set V}, Brick R K → K ⊆ D → ∃ d, Generates Z K d

namespace ScalarModel
variable (M : ScalarModel F Z)
include M
omit [FiniteDimensional ℂ V]

theorem vanish (s : ASec F U) (h : K ⊆ region U) (x : V) (hx : x ∈ K) :
    Vanish Z (M.val s) x := by
  filter_upwards [(region_open U).mem_nhds (h hx)] with y hy
  exact M.zero s _ hy

theorem near (h : K ⊆ region U) (hf : AnalyticOnNhd ℂ f K)
    (hz : ∀ x ∈ K, Vanish Z f x) :
    ∃ P : Opens D, K ⊆ region P ∧ P ≤ U ∧ ∃ s : ASec F P, EqOn (M.val s) f (region P) := by
  let C := {x | x ∈ region U ∧ AnalyticAt ℂ f x ∧ (x ∈ Z → f x = 0)}
  refine ⟨inside D C,inside_near (h.trans (region_sub U)) ?_,
    region_le (fun _ hx => (region_inside D C hx).1),M.realize f
    (fun _ hx => (region_inside D C hx).2.1) (fun _ hx => (region_inside D C hx).2.2)⟩
  intro x hx
  exact Filter.inter_mem ((region_open U).mem_nhds (h hx))
    (Filter.inter_mem (hf x hx).eventually_analyticAt (hz x hx))

theorem split (h : PrincipalBricks R D Z) : Splittable R F := by
  intro A B ha hb hab hs U W hu hw s
  obtain ⟨d,hd,hz,hg⟩ := h hab (union_subset (hu.trans (region_sub _)) (hw.trans (region_sub _)))
  have hi : A ∩ B ⊆ region (U ⊓ W) := by rw [region_inf]; exact inter_subset_inter hu hw
  obtain ⟨b,ba,be⟩ := hg (A ∩ B) (inter_subset_left.trans subset_union_left) _
    ((M.hol s).mono hi) (M.vanish s hi)
  obtain ⟨g,k,ag,bk,he⟩ := hs b ba
  obtain ⟨Y,ay,iu,u,eu⟩ := M.near hu ((hd.mono subset_union_left).mul ag)
    (fun x hx => (hz x (.inl hx)).mono (fun y hy h => by simp [hy h]))
  obtain ⟨T,bt,iw,v,ev⟩ := M.near hw ((hd.mono subset_union_right).mul bk)
    (fun x hx => (hz x (.inr hx)).mono (fun y hy h => by simp [hy h]))
  let G := {x | M.val s x = d x * g x - d x * k x}
  have hg' : A ∩ B ⊆ region (inside D G) := by
    refine inside_near (hi.trans (region_sub _)) ?_
    intro x hx
    filter_upwards [be x hx,he x hx] with y hy hy'
    exact hy.trans (by rw [hy',mul_sub])
  obtain ⟨P,Q,hp,hq,i,j,l⟩ := shrink_overlap ha.compact hb.compact ay bt hg'
  refine ⟨P,Q,hp,hq,i.trans iu,j.trans iw,rr F i u,rr F j v,M.ext _ _ ?_⟩
  intro x hx
  have hxy := region_mono (inf_le_left.trans i : P ⊓ Q ≤ Y) hx
  have hxt := region_mono (inf_le_right.trans j : P ⊓ Q ≤ T) hx
  rw [M.res _ _ hx,M.sub _ _ x hx,rr_rr,rr_rr,M.res _ _ hx,M.res _ _ hx,eu hxy,ev hxt]
  exact region_inside D G (region_mono l hx)

end ScalarModel


omit [FiniteDimensional ℂ V] in
theorem ScalarModel.approx (M : ScalarModel F Z) (E : Exhaustion R D)
    (h : PrincipalBricks R D Z) : E.Approx (M.small E) := by
  intro n s
  let K := E.K (n+1)
  let L := E.K (n+3)
  have hi : K ⊆ L := (E.inner (n+1)).trans
    ((region_mono (E.inc (n+1))).trans (E.outer (n+2)))
  obtain ⟨d,hd,hz,hg⟩ := h (E.brick (n+3)) (E.sub _)
  obtain ⟨b,hb,he⟩ := hg K hi _ ((M.hol s).mono (E.inner _)) (M.vanish s (E.inner _))
  have hk : Brick R K := E.brick _
  obtain ⟨C,hC⟩ := hk.compact.exists_bound_of_continuousOn (hd.mono hi).continuousOn
  have heps : 0 < (1/2:ℝ)^n / (|C| + 1) := by positivity
  obtain ⟨g,ha,ha'⟩ := runge hk.compact hk.convex (E.brick (n+3)).compact hb heps
  obtain ⟨t,ht⟩ := M.realize (fun x => d x * g x) ((hd.mul ha).mono (E.outer (n+2)))
    (fun x hx z => by rw [(hz x (E.outer _ hx)).self_of_nhds z,zero_mul])
  refine ⟨t,?_⟩
  intro x hx
  have hx' := region_mono (E.inc n) hx
  have hx'' := region_mono (E.inc (n+1)) hx'
  have xk : x ∈ K := E.outer n hx
  rw [M.res _ _ hx,M.sub _ _ _ hx',M.res _ _ hx',ht hx'',(he x xk).self_of_nhds,
    ← mul_sub,norm_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left ((hC _ xk).trans (by linarith [le_abs_self C] : C ≤ |C|+1))
      (norm_nonneg _)).trans ((lt_div_iff₀ (by positivity : 0 < |C| + 1)).mp (ha' x xk)).le

theorem ScalarModel.acyclic (M : ScalarModel F Z) (E : Exhaustion R D)
    (h : PrincipalBricks R D Z) (n : ℕ) : Subsingleton (F.H (n+1)) :=
  Cartan.acyclic E (M.split h) (M.approx E h) (M.sum E) n

omit [FiniteDimensional ℂ V] in
theorem principal_empty (R : Axes V) (D : Opens V) : PrincipalBricks R D ∅ := by
  intro K _ _
  refine ⟨fun _ => 1,analyticOnNhd_const,fun _ _ => Eventually.of_forall
    (fun _ h => False.elim h),fun _ _ f hf _ => ⟨f,hf,fun _ _ => ?_⟩⟩
  exact Eventually.of_forall (fun x => (one_mul (f x)).symm)

theorem structure_vanishing (E : Exhaustion R D) (n : ℕ) :
    Subsingleton ((O D).H (n+1)) :=
  (scalarO D).acyclic E (principal_empty R D) n

theorem ideal_vanishing (E : Exhaustion R D) (Z : Set D)
    (h : PrincipalBricks R D (AnalyticSheaf.ambientSubset D Z)) (n : ℕ) :
    Subsingleton ((I D Z).H (n+1)) :=
  (scalarI D Z).acyclic E h n

end Oka.Cartan
