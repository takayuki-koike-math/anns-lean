module

public import Oka.LinearTower

/-! A varying depth suffices for comparison of inverse limits of vector spaces. The depth may depend on the target order. -/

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


/-- A diagram on the natural numbers with arrows from higher to lower indices. -/
structure Diagram (E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)] where
  down : ∀ {i j : ℕ}, i ≤ j → E j →ₗ[ℂ] E i
  comp : ∀ {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) (x : E k),
    down h (down g x) = down (h.trans g) x

variable (A : Diagram E) (B : Diagram F)

def Diagram.arrows : Transitions E :=
  fun _ _ => A.down (Nat.le_add_left _ _)

theorem Diagram.compatible (y : limit A.arrows) {i j : ℕ} (h : i ≤ j) :
    A.down h (y.val j) = y.val i := by
  obtain ⟨k,rfl⟩ : ∃ k, j = k+i := ⟨j-i,by omega⟩
  exact y.property k i

variable (φ : ∀ n, E n →ₗ[ℂ] F n)
variable (e : ∀ {i j : ℕ} (h : i ≤ j) (x : E j), B.down h (φ j x) = φ i (A.down h x))

def Diagram.induced : limit A.arrows →ₗ[ℂ] limit B.arrows :=
  map φ (fun _ _ x => e _ x)

theorem Diagram.induced_apply (x : limit A.arrows) (n : ℕ) :
    (A.induced B φ e x).val n = φ n (x.val n) := rfl

/-- Pro-injectivity and pro-surjectivity at possibly varying depths. -/
theorem threshold_bijective
    (hk : ∀ n : ℕ, ∃ j : ℕ, ∃ h : n ≤ j,
      ∀ x y, φ j x = φ j y → A.down h x = A.down h y)
    (hl : ∀ n : ℕ, ∃ j : ℕ, ∃ h : n ≤ j, (B.down h).range ≤ (φ n).range) :
    Function.Bijective (A.induced B φ e) := by
  constructor
  · intro x y he
    refine Subtype.ext (funext fun n => ?_)
    obtain ⟨j,h,hj⟩ := hk n
    rw [← A.compatible x h,← A.compatible y h]
    exact hj _ _ (congrArg (fun w : limit B.arrows => w.val j) he)
  · intro y
    have lift (n : ℕ) : ∃ a, φ n a = y.val n := by
      obtain ⟨j,h,hn⟩ := hl n
      exact hn ⟨_,B.compatible y h⟩
    choose x hx using lift
    choose k h hk' using hk
    let w (n : ℕ) := A.down (h n) (x (k n))
    have hw (i j : ℕ) (le : k i ≤ j) : A.down ((h i).trans le) (x j) = w i := by
      rw [← A.comp (h i) le]
      apply hk' i
      rw [← e,hx,hx,B.compatible y le]
    have hw' : w ∈ limit A.arrows := by
      intro l n
      let j := max (k (l+n)) (k n)
      have a := hw (l+n) j (le_max_left _ _)
      have b := hw n j (le_max_right _ _)
      rw [← a,← b,Diagram.arrows,A.comp]
    refine ⟨⟨w,hw'⟩,Subtype.ext (funext fun n => ?_)⟩
    change φ n (A.down (h n) (x (k n))) = y.val n
    rw [← e,hx,B.compatible y (h n)]

end Oka.Grauert.Tower
