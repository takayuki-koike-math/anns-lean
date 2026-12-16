module

public import Oka.ModuleFlasque
public import Oka.GrauertClasses

/-! Compute the local exactness required of the pushed injective resolution
using ordinary cohomology of the underlying abelian sheaf on open subspaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
open Cartan
open Stein SiteSections
variable (J₀ : InjectiveResolution M) {n : ℕ}


abbrev coho (M : SheafOfModules.{0} R) (U : Opens Y) (n : ℕ) :=
  ((Open.ab U).obj (under M)).H n

def Acyclic (M : SheafOfModules.{0} R) (U : Opens Y) : Prop :=
  ∀ n : ℕ, 0 < n → Subsingleton (coho M U n)

namespace Resolution

abbrev term (n : ℕ) := J₀.cocomplex.X n
abbrev d (n : ℕ) := J₀.cocomplex.d n (n+1)

def syz : ℕ → SheafOfModules.{0} R
  | 0 => M
  | n+1 => kernel (d J₀ (n+1))

def inc : ∀ n, syz J₀ n ⟶ term J₀ n
  | 0 => J₀.ι.f 0
  | n+1 => kernel.ι (d J₀ (n+1))

instance inc_mono (n : ℕ) : Mono (inc J₀ n) := by
  cases n with
  | zero => exact inferInstanceAs (Mono (J₀.ι.f 0))
  | succ n => exact inferInstanceAs (Mono (kernel.ι (d J₀ (n+1))))

theorem inc_d (n : ℕ) : inc J₀ n ≫ d J₀ n = 0 := by
  cases n with
  | zero => exact J₀.ι_f_zero_comp_complex_d
  | succ n => exact kernel.condition _

theorem inc_exact (n : ℕ) :
    (ShortComplex.mk _ _ (inc_d J₀ n)).Exact := by
  cases n with
  | zero => exact J₀.exact₀
  | succ n => exact ShortComplex.exact_kernel (d J₀ (n+1))

def proj (n : ℕ) : term J₀ n ⟶ syz J₀ (n+1) :=
  kernel.lift (d J₀ (n+1)) (d J₀ n) (J₀.cocomplex.d_comp_d _ _ _)

theorem proj_inc (n : ℕ) : proj J₀ n ≫ inc J₀ (n+1) = d J₀ n :=
  kernel.lift_ι _ _ _

def row (n : ℕ) : ShortComplex (SheafOfModules.{0} R) :=
  ShortComplex.mk (inc J₀ n) (proj J₀ n) (by
    rw [← cancel_mono (inc J₀ (n+1)),Category.assoc,proj_inc,inc_d,zero_comp])

theorem row_exact (n : ℕ) : (row J₀ n).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (inc_mono J₀ n)
    ((ShortComplex.exact_iff_epi_kernel_lift _).mp (J₀.exact_succ n))
  apply (Transfer.exact_iff _).mpr
  intro V x hx
  change action (proj J₀ n) V x = 0 at hx
  apply (Transfer.exact_iff _).mp (inc_exact J₀ n)
  change action (d J₀ n) V x = 0
  rw [← proj_inc,← action_comp,hx,map_zero]

theorem vanish (j k : ℕ) (h : Subsingleton (coho M U (k+1+j))) :
    Subsingleton (coho (syz J₀ j) U (k+1)) := by
  induction j generalizing k with
  | zero => exact h
  | succ j ih =>
    let S := ((row J₀ j).map (SheafOfModules.toSheaf R)).map (Open.ab U)
    have hs : S.ShortExact := Open.shortExact U (under_exact (row_exact J₀ j))
    have ha : Subsingleton (S.X₁.H (k+2)) := ih (k+1) (by rwa [show k+1+1+j = k+1+(j+1) by omega])
    have h₂ : Subsingleton (S.X₂.H (k+1)) :=
      flasque_acyclic k (Open.flasque U (flasque (term J₀ j)))
    change Subsingleton (S.X₃.H (k+1))
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := Sheaf.H.longSequence_exact₃ hs x rfl (ha.elim _ _)
    obtain ⟨b,rfl⟩ := Sheaf.H.longSequence_exact₃ hs y rfl (ha.elim _ _)
    rw [h₂.elim a b]

theorem surj (n : ℕ) (h : Subsingleton (coho M U (n+1))) :
    Function.Surjective (action (proj J₀ n) U) := by
  have hv := vanish (U := U) J₀ n 0 (by rwa [show 0+1+n = n+1 by omega])
  have ht := lift_of_vanish (Open.shortExact U (under_exact (row_exact J₀ n))) hv
  change Function.Surjective (action (proj J₀ n) (Open.up U ⊤)) at ht
  rwa [show Open.up U ⊤ = U from le_antisymm (Open.up_le U) (Open.up_top U)] at ht

/-- Exactness in positive degree on the specified open, with no shrinking. -/
def ExactOn (U : Opens Y) (n : ℕ) : Prop :=
  ∀ x : Sec (term J₀ (n+1)) U, action (d J₀ (n+1)) U x = 0 →
    ∃ y, action (d J₀ n) U y = x

theorem exactOn (n : ℕ) (h : Subsingleton (coho M U (n+1))) : ExactOn J₀ U n := by
  intro x hx
  obtain ⟨z,hz⟩ := exists_kernelSection (d J₀ (n+1)) U x hx
  obtain ⟨y,hy⟩ := surj J₀ n h z
  refine ⟨y,?_⟩
  rw [← proj_inc,← action_comp,hy]
  exact hz

end Resolution

end Oka.Grauert
