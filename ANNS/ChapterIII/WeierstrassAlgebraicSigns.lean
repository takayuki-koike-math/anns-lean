module

public import ANNS.ChapterIII.WeierstrassControl

/-! # Signs of continuous choices of roots of nonzero polynomials -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open CWBridge

variable {E Y ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    {f : Y → E} {g : Y → ℝ} {a : List (Y → ℝ)} {T : Triangulation Y ι}

/-- Coefficients are in increasing order. The polynomial can change degree. -/
def horner (g : Y → ℝ) (a : List (Y → ℝ)) : Y → ℝ :=
  a.foldr (fun b q x => b x + g x * q x) 0

theorem continuous_horner (hg : Continuous g) (ha : ∀ b ∈ a, Continuous b) :
    Continuous (horner g a) := by
  induction a with
  | nil => exact continuous_const
  | cons b l ih =>
    exact (ha _ List.mem_cons_self).add (hg.mul (ih (fun c hc => ha c (List.mem_cons_of_mem _ hc))))

/-- Strip the common power of the variable along the open simplex.
This isolates zero without choosing or numbering any other root. -/
theorem horner_near (hg : Continuous g) (ha : ∀ b ∈ a, Continuous b)
    {x : Y} (hx : g x = 0) (hn : ∃ b ∈ a, b x ≠ 0)
    (ht : ∀ b ∈ a, b x = 0 → ∀ y, Shared T x y → b y = 0)
    (he : ∀ y, Shared T x y → g y ≠ 0 → horner g a y = 0) :
    ∀ᶠ y in 𝓝 x, Shared T x y → g y = 0 := by
  induction a with
  | nil => simp at hn
  | cons b l ih =>
    by_cases hb : b x = 0
    · apply ih (fun c hc => ha c (List.mem_cons_of_mem _ hc))
      · obtain ⟨c,hc,hn'⟩ := hn
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (hn' hb).elim
        exact ⟨c,hc,hn'⟩
      · exact fun c hc => ht c (List.mem_cons_of_mem _ hc)
      intro y hxy hy
      have hh := he y hxy hy
      simp only [horner,List.foldr_cons,ht b List.mem_cons_self hb y hxy,zero_add] at hh
      exact (mul_eq_zero.mp hh).resolve_left hy
    have hn' : horner g (b :: l) x ≠ 0 := by simpa [horner,hx] using hb
    filter_upwards [(continuous_horner hg ha).continuousAt.eventually_ne hn'] with y hy
    exact fun hxy => by_contra (fun h => hy (he y hxy h))

theorem zero_shared (hg : Continuous g) (ha : ∀ b ∈ a, Continuous b)
    (hn : ∀ x, ∃ b ∈ a, b x ≠ 0) (he : ∀ x, horner g a x = 0)
    (ht : ∀ b ∈ a, ∀ {x y}, Shared T x y → (b x = 0 ↔ b y = 0))
    {x y} (hxy : Shared T x y) (hx : g x = 0) : g y = 0 := by
  obtain ⟨s,hx',hy'⟩ := hxy
  let S := stratum T s
  let _ : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.mp (FiniteLift.stratum_preconnected (hx'.mem (T.homeomorph x).property))
  have hc : IsClosed {z : S | g z.val = 0} :=
    isClosed_eq (hg.comp continuous_subtypeVal) continuous_const
  have ho : IsOpen {z : S | g z.val = 0} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have h := horner_near (T := T) hg ha hz (hn z.val)
      (fun b hb h' _ e => (ht b hb e).mp h') (fun u _ _ => he u)
    have hu : Tendsto (Subtype.val : S → Y) (𝓝 z) (𝓝 z.val) := continuous_subtypeVal.continuousAt
    filter_upwards [hu.eventually h] with u hu'
    exact hu' ⟨s,z.property,u.property⟩
  exact (IsClopen.eq_univ ⟨hc,ho⟩ ⟨⟨x,hx'⟩,hx⟩).ge (mem_univ (⟨y,hy'⟩ : S))

theorem algebraic_signs (hg : Continuous g) (ha : ∀ b ∈ a, Continuous b)
    (hn : ∀ x, ∃ b ∈ a, b x ≠ 0) (he : ∀ x, horner g a x = 0)
    (ht : ∀ b ∈ a, Controls f (fun x y => b x = 0 ↔ b y = 0)) :
    Controls f (fun x y => MatchSign (g x) (g y)) := by
  let I := {b | b ∈ a}
  let _ : Finite I := (List.finite_toSet a).to_subtype
  obtain ⟨P,hp,hr⟩ := Controls.all (Q := fun b : I => fun x y => b.val x = 0 ↔ b.val y = 0)
    (fun b => ht _ b.property)
  apply Controls.sign _ hg
  refine ⟨P,hp,?_⟩
  intro κ W hw x y hxy
  have h (b) (hb : b ∈ a) {u v} (e : Shared W u v) := hr κ W hw e ⟨b,hb⟩
  exact ⟨zero_shared hg ha hn he h hxy,zero_shared hg ha hn he h hxy.symm⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
