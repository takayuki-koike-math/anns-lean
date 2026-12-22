module

public import ANNS.ChapterIII.DiskFiberPole

/-! # ANNS III.2.88. Simultaneous projections for finitely many branches of possibly different dimensions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
open Plurisubharmonic.Envelope Poles
open Atlas.Removal
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}
namespace Pieces
variable {L M : List (Piece n)} {P : Piece n}

def weight : List (Piece n) → ℕ
  | [] => 0
  | P :: L => P.q + weight L

def support : List (Piece n) → Set (H n)
  | [] => ∅
  | P :: L => P.Z ∪ support L

def single : List (Piece n) → H n → Prop
  | [],_ => True
  | P :: L,z => P.Single z ∧ single L z

def sum : List (Piece n) → (H n → ℝ) → H n → WithBot ℝ
  | [],_ => 0
  | P :: L,u => P.total u + sum L u

theorem positive (hx : x ∈ support L) : 0 < weight L := by
  cases L with
  | nil => exact hx.elim
  | cons P L => exact Nat.add_pos_left P.pos _

theorem weight_append (L M : List (Piece n)) : weight (L ++ M) = weight L + weight M := by
  induction L <;> simp [weight, *, Nat.add_assoc]

theorem support_append (L M : List (Piece n)) : support (L ++ M) = support L ∪ support M := by
  induction L <;> simp [support, *, union_assoc]

theorem single_append : single (L ++ M) x ↔ single L x ∧ single M x := by
  induction L <;> simp [single, *, and_assoc]

theorem common_pole (hs : single L x) :
    ∃ f : H n → WithBot ℝ, PS f x ∧ ∀ᶠ z in 𝓝 x, f z = ⊥ ↔ single L z := by
  induction L with
  | nil => exact ⟨_,ps_const x ⊥,Eventually.of_forall fun _ => iff_of_true rfl trivial⟩
  | cons P L ih =>
    obtain ⟨a,ha,he⟩ := hs.1.pole
    obtain ⟨b,hb,he'⟩ := ih hs.2
    refine ⟨a ⊔ b,ha.max hb,?_⟩
    filter_upwards [he,he'] with z hz hz'
    rw [Pi.sup_apply,sup_eq_bot_iff,hz,hz']
    rfl

theorem sum_ps (hs : single L x) (hu : Tests U u)
    (hi : ∀ᶠ z in 𝓝 x, z ∈ support L → z ∈ U) :
    PS (sum L u) x ∧ sum L u x = ((weight L * u x : ℝ) : WithBot ℝ) := by
  induction L with
  | nil => exact ⟨ps_const _ _,by simp [sum,weight]⟩
  | cons P L ih =>
    have hP := hi.mono fun _ h (hz : _ ∈ P.Z) => h (Or.inl hz)
    obtain ⟨hp,he⟩ := ih hs.2 (hi.mono fun _ h hz => h (Or.inr hz))
    refine ⟨(hs.1.total_ps hu hP).add hp,?_⟩
    rw [sum,Pi.add_apply,hs.1.total_eq hu hP,he,← WithBot.coe_add,weight,Nat.cast_add,add_mul]

theorem sum_near (hs : single L x) (hu : Tests U u)
    (hi : ∀ᶠ z in 𝓝 x, z ∈ support L → z ∈ U) (hc : u x < c) :
    ∀ᶠ z in 𝓝 x, sum L u z ≤ ((weight L * c : ℝ) : WithBot ℝ) ∧
      (z ∈ support L → sum L u z ≤ (((weight L - 1 : ℝ) * c + u z : ℝ) : WithBot ℝ)) ∧
      (single L z → sum L u z = ((weight L * u z : ℝ) : WithBot ℝ)) := by
  induction L with
  | nil => simp [support,weight,sum]
  | cons P L ih =>
    have hP := hi.mono fun _ h (hz : _ ∈ P.Z) => h (Or.inl hz)
    have hL := ih hs.2 (hi.mono fun _ h hz => h (Or.inr hz))
    filter_upwards [hs.1.nearby hu hP hc,hL] with z hp hl
    rw [sum,Pi.add_apply,weight,Nat.cast_add]
    refine ⟨?_,?_,?_⟩
    · rw [add_mul,WithBot.coe_add]
      exact add_le_add hp.1 hl.1
    · rintro (h|h)
      · refine (add_le_add (hp.2.1 h) hl.1).trans_eq ?_
        rw [← WithBot.coe_add]
        congr 1
        ring
      refine (add_le_add hp.1 (hl.2.1 h)).trans_eq ?_
      rw [← WithBot.coe_add]
      congr 1
      ring
    · intro h
      rw [hp.2.2 h.1,hl.2.2 h.2,← WithBot.coe_add,add_mul]

end Pieces

end ANNS.ChapterIII.DiskExtension

