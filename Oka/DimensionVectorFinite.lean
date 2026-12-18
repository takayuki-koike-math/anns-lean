module

public import Oka.ClosedFibreSimultaneous
public import Oka.AnalyticIntersections

/-! Finite lower intervals of the componentwise order on sequences that are zero from a given index on. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVector
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {h : Y → ℕ → ℕ} {p : Y} {m : ℕ} {v w : ℕ → ℕ}

/-- The degrees at and above the specified bound vanish. -/
def Ends (v : ℕ → ℕ) (m : ℕ) : Prop := ∀ i ≥ m, v i = 0

theorem Ends.mono (e : Ends v m) (t : w ≤ v) : Ends w m :=
  fun i hi => Nat.eq_zero_of_le_zero ((t i).trans_eq (e i hi))

theorem Ends.finite (e : Ends v m) : (Set.Iic v).Finite := by
  let F : Set.Iic v → ((i : Fin m) → Fin (v i.val + 1)) :=
    fun x i => ⟨x.val i.val,Nat.lt_succ_of_le (x.property i.val)⟩
  have t : Function.Injective F := by
    intro x y eq
    apply Subtype.ext
    funext i
    by_cases hi : i < m
    · exact congrArg Fin.val (congrFun eq ⟨i,hi⟩)
    · exact (e.mono x.property i (le_of_not_gt hi)).trans
        (e.mono y.property i (le_of_not_gt hi)).symm
  exact Finite.of_injective F t

theorem Ends.finite_values (e : ∀ p, ∃ m, Ends (h p) m)
    (t : ∀ p, ∀ᶠ y in 𝓝 p, h y ≤ h p) {K : Set Y} (k : IsCompact K) :
    (h '' K).Finite := by
  choose U sub o mem using fun p => mem_nhds_iff.mp (t p)
  obtain ⟨s,hs⟩ := k.elim_finite_subcover U o (fun p _ => mem_iUnion.mpr ⟨p,mem p⟩)
  apply (s.finite_toSet.biUnion (fun p _ => (e p).elim (fun _ w => w.finite))).subset
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨p,hp,hw⟩ := mem_iUnion₂.mp (hs hy)
  exact mem_iUnion₂.mpr ⟨p,hp,sub p hw⟩
end Oka.Grauert.DimensionVector
