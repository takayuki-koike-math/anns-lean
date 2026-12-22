module

public import ANNS.ChapterIII.KazamaPuncturedAtlas
public import ANNS.ChapterIII.PeriodicLogDescent

/-! # ANNS III.2.202. Exponential uniformization of the product of the two punctured planes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

abbrev E := ℂ × ℂ
abbrev Ω := sheet starPlane
abbrev Index := ℤ × ℤ

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

def expPair (x : E) : E := (Complex.exp x.1,Complex.exp x.2)
def logPair (z : E) : E := (Complex.log z.1,Complex.log z.2)
def logAround (z v : E) : E := (branch z.1 v.1,branch z.2 v.2)

theorem exp_mem (x : E) : expPair x ∈ Ω := ⟨Complex.exp_ne_zero _,Complex.exp_ne_zero _⟩

theorem exp_log (h : y ∈ Ω) : expPair (logPair y) = y :=
  Prod.ext (Complex.exp_log h.1) (Complex.exp_log h.2)

theorem local_exp (h : y ∈ Ω) (k : x ∈ Ω) : expPair (logAround y x) = x :=
  Prod.ext (branch_exp h.1 k.1) (branch_exp h.2 k.2)

theorem log_analytic (h : y ∈ Ω) : AnalyticAt ℂ (logAround y) y :=
  ((branch_analytic h.1).comp analyticAt_fst).prod ((branch_analytic h.2).comp analyticAt_snd)

theorem exp_analytic (x : E) : AnalyticAt ℂ expPair x :=
  analyticAt_fst.cexp.prod analyticAt_snd.cexp

/-- The two vertical exponential periods of the universal covering. -/
def per : Index →+ E where
  toFun k := ((k.1:ℂ)*τ,(k.2:ℂ)*τ)
  map_zero' := by simp
  map_add' v w := by simp [add_mul]

theorem per_inj : Injective per := by
  intro v w e
  have i : (v.1 : ℂ) = w.1 := mul_right_cancel₀ τ_ne_zero (congrArg Prod.fst e)
  have j : (v.2 : ℂ) = w.2 := mul_right_cancel₀ τ_ne_zero (congrArg Prod.snd e)
  exact Prod.ext (by exact_mod_cast i) (by exact_mod_cast j)

theorem exp_eq : expPair x = expPair y ↔ ∃ k : Index,x = y + per k := by
  constructor
  · intro e
    obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Prod.fst e)
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Prod.snd e)
    exact ⟨(m,n),Prod.ext hm hn⟩
  rintro ⟨k,rfl⟩
  exact Prod.ext (Complex.exp_eq_exp_iff_exists_int.mpr ⟨k.1,rfl⟩)
    (Complex.exp_eq_exp_iff_exists_int.mpr ⟨k.2,rfl⟩)

theorem exp_per (x : E) (k : Index) : expPair (x + per k) = expPair x :=
  exp_eq.mpr ⟨k,rfl⟩

end ANNS.ChapterIII.Kazama.Toroidal
