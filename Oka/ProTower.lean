module

public import Oka.LinearTower

/-! An inverse-limit argument for comparison maps with uniformly pro-zero kernels. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Tower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {E F : ℕ → Type}
variable [∀ n, AddCommGroup (E n)] [∀ n, AddCommGroup (F n)]
variable [∀ n, Module ℂ (E n)] [∀ n, Module ℂ (F n)]
variable {t : Transitions E} {s : Transitions F}
variable (φ : ∀ n, E n →ₗ[ℂ] F n)
variable (e : ∀ k n x, s k n (φ (k+n) x) = φ n (t k n x))


def Commuting (t : Transitions E) : Prop :=
  ∀ (x : ∀ n, E n) (k b n : ℕ),
    t k n (t b (k+n) (x (b+(k+n)))) = t b n (t k (b+n) (x (k+(b+n))))

def ProKernel (φ : ∀ n, E n →ₗ[ℂ] F n) (t : Transitions E) (b : ℕ) : Prop :=
  ∀ n x, φ (b+n) x = 0 → t b n x = 0

theorem ProKernel.equal {φ : ∀ n, E n →ₗ[ℂ] F n} {b : ℕ} (i : ProKernel φ t b)
    (n : ℕ) (x y : E (b+n)) (h : φ (b+n) x = φ (b+n) y) :
    t b n x = t b n y := by
  have hv := i n (x-y) (by rw [map_sub,h,sub_self])
  rwa [map_sub,sub_eq_zero] at hv

theorem pro_bijective {b : ℕ} (ct : Commuting t) (i : ProKernel φ t b)
    (h : ∀ (y : limit s) n, ∃ x, φ n x = y.val n) :
    Function.Bijective (map φ e) := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext n
    rw [← x.property b n,← y.property b n]
    exact i.equal _ _ _ (congrArg (fun w : limit s => w.val (b+n)) he)
  · intro y
    choose x hx using h y
    let w (n : ℕ) := t b n (x (b+n))
    have hw : w ∈ limit t := by
      intro k n
      unfold w
      rw [ct x k b n]
      apply i.equal
      rw [← e,hx,hx,y.property k (b+n)]
    refine ⟨⟨w,hw⟩,Subtype.ext ?_⟩
    funext n
    change φ n (t b n (x (b+n))) = y.val n
    rw [← e,hx,y.property b n]

end Oka.Grauert.Tower
