module

public import Oka.ParameterCoherence

/-! Successive quotient by a list of sections on an arbitrary analytic thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Parameter
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (T : Thickening R A)
variable (M : SheafOfModules.{0} R) {N P : SheafOfModules.{0} R}
variable {l m r : List (Coeff R ⊤)}


/-- The order records the order of successive quotients. -/
def cut (M : SheafOfModules.{0} R) : List (Coeff R ⊤) → SheafOfModules.{0} R
  | [] => M
  | z::l => cut (modBy T M z) l

def π (M : SheafOfModules.{0} R) :
    (l : List (Coeff R ⊤)) → M ⟶ cut T M l
  | [] => 𝟙 M
  | z::l => cokernel.π (times T M z) ≫ π (modBy T M z) l

instance epi_π (l : List (Coeff R ⊤)) : Epi (π T M l) := by
  induction l generalizing M with
  | nil => exact inferInstanceAs (Epi (𝟙 M))
  | cons z l ih =>
    have := ih (modBy T M z)
    exact inferInstanceAs (Epi (cokernel.π (times T M z) ≫ π T (modBy T M z) l))

theorem π_kills {z : Coeff R ⊤} (hz : z ∈ l) : times T M z ≫ π T M l = 0 := by
  induction l generalizing M with
  | nil => exact False.elim (List.not_mem_nil hz)
  | cons s l ih =>
    rw [π]
    rcases List.mem_cons.mp hz with rfl | h
    · rw [← Category.assoc,cokernel.condition,zero_comp]
    · rw [← Category.assoc,Parameter.natural,Category.assoc,ih _ h,comp_zero]

theorem cut_killed {z : Coeff R ⊤} (hz : z ∈ l) :
    times T (cut T M l) z = 0 := by
  rw [← cancel_epi (π T M l),← Parameter.natural,π_kills T M hz,comp_zero]

theorem lift (a : M ⟶ N) (h : ∀ z ∈ l, times T M z ≫ a = 0) :
    ∃ b : cut T M l ⟶ N, π T M l ≫ b = a := by
  induction l generalizing M with
  | nil => exact ⟨a,Category.id_comp _⟩
  | cons s l ih =>
    let d := cokernel.desc _ a (h s List.mem_cons_self)
    have e : cokernel.π (times T M s) ≫ d = a := cokernel.π_desc _ _ _
    have hd (z) (hz : z ∈ l) : times T (modBy T M s) z ≫ d = 0 := by
      rw [← cancel_epi (cokernel.π (times T M s)),← Category.assoc,← Parameter.natural,
        Category.assoc,e,h z (List.mem_cons_of_mem _ hz),comp_zero]
    obtain ⟨b,hb⟩ := ih _ d hd
    exact ⟨b,by rw [π,Category.assoc,hb,e]⟩

theorem coherent (h : Coherent R M) (l : List (Coeff R ⊤)) : Coherent R (cut T M l) := by
  induction l generalizing M with
  | nil => exact h
  | cons z l ih => exact ih _ (cokernel_coherent (times T M z) h.1 h)

theorem support (l : List (Coeff R ⊤)) : moduleSupport (cut T M l) ⊆ moduleSupport M :=
  epi_support M (π T M l)

end Oka.Grauert.Adic
