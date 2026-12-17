module

public import ANNS.ChapterIII.PolydiscLimits
public import ANNS.ChapterIII.HolomorphicSections

/-! # ANNS III.1, p.365. Compact-open algebra of the same holomorphic functions as the structure sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ANNS.ChapterIII.Holomorphic

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Set Filter
open scoped Topology ContDiff

variable {n : ℕ} {V : Opens (H n)}

/-- This representative is zero away from the open set. -/
def fill (V : Opens (H n)) (f : V → ℂ) (x : H n) : ℂ :=
  if hx : x ∈ V then f ⟨x,hx⟩ else 0

@[simp] theorem fill_apply (f : V → ℂ) (x : V) : fill V f x.val = f x := by
  simp [fill]

theorem fill_off (f : V → ℂ) {x : H n} (hx : x ∉ V) : fill V f x = 0 := by
  simp [fill,hx]

theorem fill_eq {f : H n → ℂ} {g : V → ℂ} (e : ∀ x : V, f x.val = g x) :
    EqOn (fill V g) f V := fun x hx ↦ (fill_apply g ⟨x,hx⟩).trans (e ⟨x,hx⟩).symm

theorem fill_analytic {g : V → ℂ} : g ∈ functions V ↔ AnalyticOnNhd ℂ (fill V g) V := by
  constructor
  · rintro ⟨f,hf,e⟩ x hx
    exact (hf x hx).congr ((fill_eq e).symm.eventuallyEq_of_mem (V.isOpen.mem_nhds hx))
  · exact fun h ↦ ⟨_,h,fill_apply g⟩

/-- The ambient topology is compact convergence on the actual domain. -/
def compactAlgebra (V : Opens (H n)) : Subalgebra ℂ C(V,ℂ) where
  carrier := {f | (f : V → ℂ) ∈ functions V}
  add_mem' hf hg := (functions V).add_mem hf hg
  mul_mem' hf hg := (functions V).mul_mem hf hg
  algebraMap_mem' c := ⟨fun _ ↦ c,fun _ _ ↦ analyticAt_const,fun _ ↦ rfl⟩

abbrev AlgebraOn (V : Opens (H n)) := ↥(compactAlgebra V)

def toHol (V : Opens (H n)) : AlgebraOn V ≃+* Hol V where
  toFun f := ⟨f.val, f.property⟩
  invFun g := ⟨⟨g.val, by
    rw [show g.val = repr g ∘ Subtype.val from funext fun x ↦ (value g x).symm]
    exact (analytic g).continuousOn.comp_continuous continuous_subtypeVal (fun x ↦ x.property)⟩,
    g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem toHol_apply (g : AlgebraOn V) (x : V) :
    (toHol V g).val x = g.val x := rfl

theorem analytic_fill (f : AlgebraOn V) : AnalyticOnNhd ℂ (fill V f.val) V :=
  fill_analytic.mp f.property

theorem empty_algebra : Subsingleton (AlgebraOn (⊥ : Opens (H n))) := by
  constructor
  intro f g
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  exact False.elim x.property

end ANNS.ChapterIII.Holomorphic
