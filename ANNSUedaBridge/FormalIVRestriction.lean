module

public import ANNSUedaBridge.FormalIVCompactRing

/-! # ANNS IV.2.14. Natural restriction on all the finite levels -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

namespace Layers
variable {A C : ℕ → Type*} [∀ n, CommRing (A n)] [∀ n, CommRing (C n)]
variable (D : Layers A) (E : Layers C)

/-- A restriction of compact sets is first given at each finite order. -/
structure Hom where
  atLevel : ∀ n, A n →+* C n
  natural : ∀ {i j : ℕ} (h : i ≤ j) x,
    E.res h (atLevel j x) = atLevel i (D.res h x)

variable {D E}
namespace Hom
variable (g : D.Hom E)

def map : D.B →+* E.B where
  toFun x := ⟨fun n => g.atLevel n (D.ev n x),fun {i j} h =>
    (g.natural h (D.ev j x)).trans (congrArg (g.atLevel i) (D.compat h x))⟩
  map_zero' := E.ext fun n => map_zero (g.atLevel n)
  map_one' := E.ext fun n => map_one (g.atLevel n)
  map_add' x y := E.ext fun n => map_add (g.atLevel n) (D.ev n x) (D.ev n y)
  map_mul' x y := E.ext fun n => map_mul (g.atLevel n) (D.ev n x) (D.ev n y)

theorem ev_map (n : ℕ) (x : D.B) : E.ev n (g.map x) = g.atLevel n (D.ev n x) := rfl

theorem map_ideal : D.ideal.map g.map ≤ E.ideal := by
  refine Ideal.map_le_iff_le_comap.mpr ?_
  intro x hx
  change E.ev 0 (g.map x) = 0
  change D.ev 0 x = 0 at hx
  rw [g.ev_map,hx,map_zero]

theorem map_power (n : ℕ) {x : D.B} (hx : x ∈ D.ideal ^ n) : g.map x ∈ E.ideal ^ n := by
  have h : (D.ideal ^ n).map g.map ≤ E.ideal ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono g.map_ideal n
  exact h (Ideal.mem_map_of_mem _ hx)

end Hom
end Layers

end ANNS.ChapterIV.SteinLimit
