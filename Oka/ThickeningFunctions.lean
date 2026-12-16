module

public import Oka.SteinCriterion

/-! Global lifting from the reduction, and simultaneous choice of embedding coordinates on the reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Thickening
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (D : Thickening R A)


abbrev scalars (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) := SheafOfModules.unit R

theorem map_raw (b : Sec (scalars R) U) (h : b ∈ D.raw (scalars R) U) : D.map U b = 0 := by
  induction h using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨a,ha,t,rfl⟩ := hs
    change D.map U (a * (show Coeff R U from t)) = 0
    rw [map_mul,ha,zero_mul]
  | zero => exact map_zero _
  | add s t _ _ hs ht =>
    exact (map_add (D.map U) s t).trans ((congrArg₂ (·+·) hs ht).trans (add_zero _))
  | smul a s _ h =>
    exact (map_mul (D.map U) a s).trans ((congrArg (D.map U a * ·) h).trans (mul_zero _))

theorem kernel_iff (b : Coeff R U) :
    D.member (M := scalars R) (U := U) b ↔ D.map U b = 0 := by
  constructor
  · intro h
    apply A.ext
    intro x
    obtain ⟨W,i,hw,hb⟩ := h x x.property
    have e : D.map W (ρ R i b) = 0 := D.map_raw _ hb
    rw [map_res] at e
    exact (A.res i ⟨x,hw⟩ _).symm.trans
      ((congrArg (A.ev ⟨x,hw⟩) e).trans ((map_zero _).trans (map_zero _).symm))
  · intro h x hx
    refine ⟨U,le_rfl,hx,?_⟩
    rw [rst_id]
    exact Submodule.subset_span ⟨b,h,(1 : Coeff R U),mul_one b⟩

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]

theorem map_surjective (H : IsStein A) (hR : Coherent R (scalars R)) :
    Function.Surjective (D.map ⊤) := by
  intro a
  choose V i hv b hb using fun x : X => D.onto a x trivial
  have h (x : X) : D.map (V x) (b x) = ρ A.R (i x) a := hb x
  have he (x y : X) (W : Opens X) (k : W ≤ V x) (l : W ≤ V y) :
      rst (scalars R) k (b x) - rst (scalars R) l (b y) ∈ (D.ideal (scalars R)).obj (op W) := by
    apply (D.kernel_iff (ρ R k (b x) - ρ R l (b y))).mpr
    rw [map_sub,D.map_res,D.map_res,h,h,Transfer.rr,Transfer.rr,sub_self]
  obtain ⟨u,hu⟩ := D.patch H (D.ideal (scalars R)) (D.part_coherent hR)
    V (fun x => ⟨x,hv x⟩) b he
  refine ⟨u,?_⟩
  apply A.ext
  intro x
  have e := (D.kernel_iff (ρ R (i x) u - b x)).mp (hu x)
  rw [map_sub,D.map_res,h,sub_eq_zero] at e
  exact (A.res (i x) ⟨x,hv x⟩ _).symm.trans
    ((congrArg (A.ev ⟨x,hv x⟩) e).trans (A.res (i x) ⟨x,hv x⟩ _))

theorem extend (H : IsStein A) (hR : Coherent R (scalars R)) {S : Set X}
    (hs : AnalyticSubset A S) {f : S → ℂ} (hf : Regular A S f) :
    ∃ a : Coeff R ⊤, ∀ x : S, A.val (D.map ⊤ a) x = f x := by
  obtain ⟨b,hb⟩ := H.extend hs hf
  obtain ⟨a,ha⟩ := D.map_surjective H hR b
  exact ⟨a,by rw [ha]; exact hb⟩

theorem lift_embedding (H : IsStein A) (hR : Coherent R (scalars R))
    {d : ℕ} (hd : EmbeddingDimensionLE A d) :
    ∃ t : Fin (6*d+3) → Coeff R ⊤,
      Topology.IsClosedEmbedding (A.tuple (D.map ⊤ ∘ t)) ∧
      A.Coordinates (D.map ⊤ ∘ t) ⊤ ∧
      ∀ z, Second.AnalyticSetAt (range (A.tuple (D.map ⊤ ∘ t))) z := by
  obtain ⟨s,he,hc,ha,_⟩ := H.closed_embedding hd
  choose t ht using fun i => D.map_surjective H hR (s i)
  have e : D.map ⊤ ∘ t = s := funext ht
  exact ⟨t,by rw [e]; exact ⟨he,hc,ha⟩⟩

end Oka.Stein.Thickening
