module

public import Oka.PerfectTail

/-! A principal reduction consists of a regular element modulo the earlier parameters and a termwise quotient of a regular cochain complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {F : Block C j I J} {G : Block C (j+1) J K} {H : Block C (j+2) K L}

structure Reduction (P : Ideal R) (t : R) (e : Arrow C E) : Prop where
  base : ∀ r : R, t * r ∈ P → r ∈ P
  regular : ∀ j, Function.Injective (fun x : C.X j => t • x)
  onto : ∀ j, Function.Surjective (e.apply j)
  kernel : ∀ j x, e.apply j x = 0 ↔ ∃ y, x = t • y

variable {e : Arrow C E}

theorem Reduction.zero (a : Reduction P t e) (j : ℕ) (x : C.X j) :
    e.apply j (t • x) = 0 := (a.kernel j _).mpr ⟨x,rfl⟩

theorem Reduction.kills (a : Reduction P t e) (h : Kills P F) :
    Kills (P ⊔ Ideal.span {t}) (F.push e) := by
  intro x hx
  obtain ⟨y,hy⟩ := hx.split
  change e.apply _ (F.lift x) = 0
  rw [h.eq hy,map_smul,a.zero]

theorem Reduction.obstruction (a : Reduction P t e) (g : Step P G H) (k : Kills P H)
    {x : C.X j} {v : J → R} {z : C.X (j+1)} {b : K → R}
    (hx : C.d j x - G.lift v = t • z) (hb : Inside P (G.out v - t • b)) :
    C.d (j+1) z = H.lift (-b) ∧ Inside P (H.out (-b)) := by
  constructor
  · apply a.regular _
    change t • C.d (j+1) z = t • H.lift (-b)
    rw [← map_smul,← hx,map_sub,C.sq,zero_sub,g.chain,k.eq hb,
      map_smul,map_neg,smul_neg]
  · have := H.finite
    have l := hb.map H.out
    rw [map_sub,map_smul,g.square,zero_sub,← smul_neg] at l
    rw [map_neg]
    exact l.principal a.base
end Oka.Grauert.Perfect
