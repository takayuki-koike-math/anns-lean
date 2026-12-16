module

public import Oka.PolyhedronLifts
public import Oka.TowerLifts
public import Oka.AmbientSeries

/-! Generating families on an exhaustion by embedded polyhedra. The generating family
used at stage n is defined two stages further out. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}


abbrev forgetMod (M : SheafOfModules.{0} A.R) : AbSheaf X := (SheafOfModules.toSheaf _).obj M

structure Frame (E : Tower A) (M : SheafOfModules.{0} A.R) where
  J : ℕ → Type
  finite : ∀ n, Fintype (J n)
  g : ∀ n, J n → Sec M (E.L (n+2))
  span : ∀ n, letI := finite n; Spans M (g n)

variable {M : SheafOfModules.{0} A.R} {E : Tower A}

theorem frames [T2Space X] (E : Tower A) (H : IsStein A) (h : Coherent A.R M) :
    Nonempty (Frame E M) := by
  choose J f g hg using fun n => (E.P (n+2)).generators H h
  exact ⟨⟨J,f,g,hg⟩⟩

namespace Frame
variable (F : Frame E M)
instance idx (n : ℕ) : Fintype (F.J n) := F.finite n

abbrev shrink (E : Tower A) (n : ℕ) : E.L n ≤ E.L (n+2) := (E.inc n).trans (E.inc _)

def gen (n : ℕ) (j : F.J n) : Sec M (E.L n) := rst M (shrink E n) (F.g n j)
abbrev Row (n : ℕ) := F.J n → Coeff A.R (E.L n)
abbrev matrix (n : ℕ) := F.J (n+1) → F.Row n

def combine (n : ℕ) : F.Row n →+ ASec (forgetMod M) (E.L n) where
  toFun a := ∑ i, a i • F.gen n i
  map_zero' := by change (∑ i, (0 : Coeff A.R (E.L n)) • F.gen n i) = (0 : Sec M (E.L n)); simp
  map_add' a b := by
    change (∑ i, (a i+b i) • F.gen n i) = (∑ i, a i • F.gen n i) + (∑ i, b i • F.gen n i)
    simp only [add_smul,Finset.sum_add_distrib]

theorem combine_def (n : ℕ) (a : F.Row n) :
    F.combine n a = ∑ i, a i • F.gen n i := rfl

def Links (n : ℕ) (m : F.matrix n) := ∀ j,
  F.combine n (m j) = rst M (E.inc n) (F.gen (n+1) j)

def bounded (n : ℕ) (m : F.matrix n) (H : ℝ) :=
  ∀ j i, (E.P n).Lift (m j i) H

theorem represent [T2Space X] (H : IsStein A) (h : Coherent A.R M) (n : ℕ)
    (s : ASec (forgetMod M) (E.L (n+1))) :
    ∃ (a : F.Row n) (b : F.J n → (E.P n).V → ℂ),
      (∀ j, AnalyticOnNhd ℂ (b j) (E.P n).K) ∧
      (∀ j (x : E.L n), A.ev x (a j) = b j ((E.P n).f x)) ∧
      F.combine n a = E.down (forgetMod M) s := by
  obtain ⟨a,b,hb,he,ha⟩ := (E.P n).represent H h (E.space n)
    (Spans.restrict (F.span n) (E.inc (n+1))) s
  simp only [rst_rst] at ha
  exact ⟨a,b,hb,he,ha⟩

theorem link [T2Space X] (H : IsStein A) (h : Coherent A.R M) (n : ℕ) :
    ∃ (m : F.matrix n) (C : ℝ), F.Links n m ∧ 0 < C ∧ F.bounded n m C := by
  choose m b hb he hm using fun j => F.represent H h n (F.gen (n+1) j)
  obtain ⟨C,hC,hb'⟩ := PathData.tuple_bound
    (F := fun p : F.J (n+1) × F.J n => b p.1 p.2)
    (E.P n).brick.compact (fun p => hb p.1 p.2)
  exact ⟨m,C,hm,hC,fun j i => ⟨b j i,(hb j i).mono (E.P n).small,
    fun _ hz => (hb' (j,i) _ ((E.P n).small hz)).le,he j i⟩⟩

def ZeroOn (S : Set X) (n : ℕ) (a : F.Row n) : Prop :=
  ∀ i (x : E.L n), x.val ∈ S → A.ev x (a i) = 0

def Small (S : Set X) (ε : ℕ → ℝ) (n : ℕ) (s : ASec (forgetMod M) (E.L n)) : Prop :=
  ∃ a : F.Row n, F.combine n a = s ∧ F.ZeroOn S n a ∧ ∀ i, (E.P n).Lift (a i) (ε n)

end Frame

end Oka.Stein
