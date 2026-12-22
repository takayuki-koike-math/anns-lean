module

public import ANNS.ChapterIII.FiberCriticalWeights

/-! # ANNS III.2.207–208. The prescribed positive-degree primitives have exactly the asserted radius in every frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Sharp

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {k : ℕ → ℕ} {ρ R S : ℝ} {m : ℕ}
variable {i j : I} {v : ℝ} {t : ℕ → ℝ}

def ExactRadius (u : ℕ → ℂ) (ρ : ℝ) : Prop :=
  (∀ z : ℂ, ‖z‖ < ρ → Summable (fun n => u n * z^n)) ∧
  (∀ z : ℂ, ρ < ‖z‖ → ¬ Summable (fun n => u n * z^n))

theorem primitive_radius (h : Threshold k (forced (error a) t) ρ) (i : I) (x : X) :
    ExactRadius (fun n => primitive a n (t n) i x) ρ := by
  have e (n : ℕ) (z : ℂ) : ‖primitive a n (t n) i x * z ^ n‖ =
      forced (error a) t n * ‖z‖ ^ n := by rw [norm_mul,norm_pow,primitive_norm,forced]
  constructor
  · intro z hz
    exact Summable.of_norm_bounded (h.converges (norm_nonneg z) hz) fun n => (e n z).le
  intro z hz p
  have l := (p.tendsto_atTop_zero.norm.comp h.strict.tendsto_atTop)
  rw [norm_zero] at l
  obtain ⟨j,hj,r⟩ := ((l.eventually (gt_mem_nhds zero_lt_one)).and
    ((h.grows hz).eventually (eventually_gt_atTop 1))).exists
  exact (show ‖primitive a (k j) (t (k j)) i x * z ^ k j‖ < 1 from hj).not_ge
    (r.le.trans_eq (e (k j) z).symm)

def Admissible (A : Opens ℂ) (t : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, Radius A R → Summable (fun n => |t n| * R^n)

theorem Admissible.restrict (h : Admissible A t) (e : D ≤ A) : Admissible D t :=
  fun R hR => h R ⟨hR.1,e hR.2⟩

theorem entire_choice (d : Rate.Data δ) (h : StrictMono k) (p : ∀ j, 0 < k j)
    (l : Tendsto (Rate.root δ ∘ k) atTop (𝓝 0)) :
    Admissible ⊤ (entireWeights k δ) ∧ Threshold k (forced δ (entireWeights k δ)) 0 :=
  ⟨fun _ r => entire_sum d h p l r.1.le,entire_threshold d h p l⟩

theorem disc_choice (d : Rate.Data δ) (h : StrictMono k) (p : ∀ j, 0 < k j)
    (l : Tendsto (Rate.root δ ∘ k) atTop (𝓝 ρ)) (hR : 0 < R) (b : Bool) :
    Admissible (Kazama.disc b R) (discWeights k R) ∧
      Threshold k (forced δ (discWeights k R)) (ρ * R) := by
  refine ⟨fun S r => disc_sum h p hR r.1.le ?_,disc_threshold d h p hR l⟩
  have y := (Kazama.mem_disc.mp r.2).1
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos r.1] at y

end ANNS.ChapterIII.FiberExpansion.Sharp
