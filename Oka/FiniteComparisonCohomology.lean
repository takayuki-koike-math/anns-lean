module

public import Oka.FiniteComparisonStep

/-! Natural additive equivalences in all degrees for the pushforward of an abelian sheaf along a finite closed map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FiniteComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F G : AbSheaf X} {f : TopCat.of X ⟶ TopCat.of Y}


structure Comparison (f : TopCat.of X ⟶ TopCat.of Y) (n : ℕ) where
  iso : ∀ F : AbSheaf X, F.H n ≃+ ((directAb f).obj F).H n
  natural : ∀ {F G : AbSheaf X} (a : F ⟶ G) (x : F.H n),
    iso G (Sheaf.H.map a n x) = Sheaf.H.map ((directAb f).map a) n (iso F x)

def zero (f : TopCat.of X ⟶ TopCat.of Y) : Comparison f 0 where
  iso F := (Sheaf.H.equiv₀ F (isTerminalTop (α := Opens X))).trans
    (Sheaf.H.equiv₀ ((directAb f).obj F) (isTerminalTop (α := Opens Y))).symm
  natural {F G} a x := by
    let u := Sheaf.H.equiv₀ F (isTerminalTop (α := Opens X))
    let v := Sheaf.H.equiv₀ ((directAb f).obj G) (isTerminalTop (α := Opens Y))
    exact (congrArg v.symm
      (Sheaf.H.equiv₀_naturality (isTerminalTop (α := Opens X)) a x).symm).trans
        (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens Y))
          ((directAb f).map a) (u x)).symm

variable [T2Space X] (h : FiniteOver f) {n : ℕ}

theorem shift (e : Comparison f n) (F : AbSheaf X) :
    ∃ u : F.H (n+1) ≃+ ((directAb f).obj F).H (n+1), ∀ x,
      u (Sheaf.H.δ (step_exact F) n (n+1) rfl x) =
        Sheaf.H.δ (directAb_exact h (step_exact F)) n (n+1) rfl (e.iso (step F).X₃ x) := by
  refine Serre.common_kernel _
    ((Sheaf.H.δ (directAb_exact h (step_exact F)) n (n+1) rfl).comp
      (e.iso (step F).X₃).toAddMonoidHom) (step_delta F n)
    ((pushed_delta h F n).comp (e.iso (step F).X₃).surjective) ?_
  intro x
  rw [AddMonoidHom.comp_apply,delta_iff,delta_iff]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨e.iso (step F).X₂ y,(e.natural (step F).g y).symm⟩
  rintro ⟨y,hy⟩
  obtain ⟨b,rfl⟩ := (e.iso (step F).X₂).surjective y
  exact ⟨b,(e.iso (step F).X₃).injective ((e.natural (step F).g b).trans hy)⟩

def succ (h : FiniteOver f) (e : Comparison f n) : Comparison f (n+1) where
  iso F := (shift h e F).choose
  natural {F G} a x := by
    obtain ⟨y,rfl⟩ := step_delta F n x
    have u : Sheaf.H.map a (n+1) (Sheaf.H.δ (step_exact F) n (n+1) rfl y) =
        Sheaf.H.δ (step_exact G) n (n+1) rfl (Sheaf.H.map (arrow a).τ₃ n y) :=
      (Sheaf.H.δ_naturality _ _ rfl (step_exact F) (step_exact G) (arrow a) y).symm
    rw [u,(shift h e G).choose_spec,(shift h e F).choose_spec,e.natural]
    exact Sheaf.H.δ_naturality _ _ rfl (directAb_exact h (step_exact F))
      (directAb_exact h (step_exact G)) (pushArrow f (arrow a)) _

def comparison (h : FiniteOver f) : ∀ q : ℕ, Comparison f q
  | 0 => zero f
  | n+1 => succ h (comparison h n)

def cohomology (h : FiniteOver f) (F : AbSheaf X) (q : ℕ) :
    F.H q ≃+ ((directAb f).obj F).H q :=
  (comparison h q).iso F

theorem natural (a : F ⟶ G) (q : ℕ) (x : F.H q) :
    cohomology h G q (Sheaf.H.map a q x) =
      Sheaf.H.map ((directAb f).map a) q (cohomology h F q x) :=
  (comparison h q).natural a x

end Oka.Grauert.FiniteComparison
