module

public import Oka.CoherentSplit
public import Oka.Runge
public import Oka.SmallKernel

/-! Generating tuples and transition coefficients on a compact exhaustion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan.Sec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open AnalyticSheaf Transfer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W T Y : Opens D}
variable {I J L : Type}
variable {M : Mod D}


variable (E : Exhaustion R D) (M : Mod D)

/-- A tuple at stage n generates on an open containing the next two stages. -/
structure Frames where
  J : ℕ → Type
  finite : ∀ n, Fintype (J n)
  g : ∀ n, J n → Vec M Unit (E.L (n+2))
  span : ∀ n, letI := finite n; Spans (all M) le_top (g n)

variable {E M}

theorem frames (E : Exhaustion R D) (h : Coherent (OX D) M) : Nonempty (Frames E M) := by
  have hg (n : ℕ) : ∃ (I : Type) (_ : Fintype I) (g : I → Vec M Unit (E.L (n+2))),
      Spans (all M) le_top g := by
    obtain ⟨U,i,hu,I,fi,g,hg⟩ := (on_brick D (E.brick (n+3))).1 h
      (by rw [region_top]; exact E.sub _) (all M) (all_finite h.1)
    let j := region_le ((E.outer (n+2)).trans hu)
    exact ⟨I,fi,cutRows j g,hg.restrict j⟩
  choose I fi g hg' using hg
  exact ⟨⟨I,fi,g,hg'⟩⟩

namespace Frames

variable (F : Frames E M)
instance idx (n : ℕ) : Fintype (F.J n) := F.finite n

abbrev shrink (E : Exhaustion R D) (n : ℕ) : E.L n ≤ E.L (n+2) := (E.inc n).trans (E.inc _)

def gen (n : ℕ) : F.J n → Vec M Unit (E.L n) := cutRows (shrink E n) (F.g n)

def matrix (n : ℕ) := F.J (n+1) → Row (F.J n) (E.L n)

def Links (n : ℕ) (m : F.matrix n) := ∀ j,
  combine (F.gen n) (m j) = rest M (E.inc n) (F.gen (n+1) j)

def bounded (n : ℕ) (m : F.matrix n) (H : ℝ) :=
  ∀ j i (x : E.L n), ‖eval x (m j i)‖ ≤ H

theorem link (h : Coherent (OX D) M) (n : ℕ) :
    ∃ (m : F.matrix n) (H : ℝ), F.Links n m ∧ 0 < H ∧ F.bounded n m H := by
  let a := E.inc (n+2)
  have hsub := (E.inner (n+1)).trans (region_mono (E.inc (n+1)))
  obtain ⟨U,hu,i,m,hm⟩ := Lifts.represent_many (on_brick D (E.brick (n+1))).2
    h hsub (F.span n) (s := cutRows a (F.g (n+1))) (fun _ => trivial)
  obtain ⟨H,hH,hb⟩ := PathData.tuple_bound (F := fun t : F.J (n+1) × F.J n => fn (m t.1 t.2))
    (E.brick (n+1)).compact (fun _ => (analytic_fn _).mono hu)
  let j := region_le ((E.outer n).trans hu)
  refine ⟨fun l => pull j (m l),H,?_,hH,?_⟩
  · intro l
    have h' := congrArg (rest M j) (hm l)
    simp only [rest_combine,cut_cut,cutRows,rest_rest] at h'
    simp only [gen,cutRows,rest_rest]
    exact h'
  · intro l r x
    dsimp only [pull]
    rw [eval_fn]
    exact (hb (l,r) _ (E.outer _ (mem_region.mpr x.property))).le

def Small (ε : ℕ → ℝ) (n : ℕ) (s : ASec (ab M) (E.L n)) :=
  ∃ b : Row (F.J n) (E.L n), combine (F.gen n) b = col (M := M) s ∧
    ∀ i (x : E.L n), ‖eval x (b i)‖ ≤ ε n

theorem approx (h : Coherent (OX D) M) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    E.Approx (F.Small ε) := by
  intro n s
  obtain ⟨U,hu,i,b,hb⟩ := Lifts.represent (on_brick D (E.brick (n+1))).2 h (E.inner (n+1))
    ((F.span n).restrict (E.inc (n+1))) (s := col (M := M) s) trivial
  choose f hf he using fun j => runge (E.brick (n+1)).compact (E.brick (n+1)).convex
    (E.brick (n+3)).compact ((analytic_fn (b j)).mono hu) (hε n)
  let a : Row (F.J n) (E.L (n+2)) := fun j => ofHol _ ((hf j).mono (E.outer _))
  let t := combine (F.g n) a
  let k := region_le ((E.outer n).trans hu)
  refine ⟨t (),pull k b - pull (shrink E n) a,?_,?_⟩
  · have e := congrArg (rest M k) hb
    rw [rest_combine,cut_cut,cut_cut,rest_rest] at e
    have ee : combine (F.gen n) (pull k b - pull (shrink E n) a) =
        rest M (E.inc n) (col (M := M) s - rest M (E.inc (n+1)) t) := by
      unfold t gen
      rw [map_sub,map_sub,rest_rest,rest_combine,e]
    rw [ee]
    funext j
    cases j
    rfl
  · intro j x
    rw [Pi.sub_apply,map_sub,eval_fn k,eval_res]
    exact (he j _ (E.outer _ (mem_region.mpr x.property))).le

end Frames

end Oka.Cartan.Sec
