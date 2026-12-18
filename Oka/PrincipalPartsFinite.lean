module

public import Oka.PrincipalPartsUpper

/-! Only finitely many entire Hilbert--Samuel functions occur on a compact set, without equidimensionality or flatness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

open HilbertSamuel

theorem AnalyticLevels.bounded (a : AnalyticLevels (X := X) H) (c : IsCompact K) (n : ℕ) :
    ∃ r, ∀ x ∈ K, H x n ≤ r := by
  let V (j : ℕ) := {x | j ≤ H x n}ᶜ
  have h : K ⊆ ⋃ j, V j := by
    intro x _
    exact mem_iUnion.mpr ⟨_,Nat.not_succ_le_self (H x n)⟩
  obtain ⟨F,t⟩ := c.elim_finite_subcover V
    (fun j => (a n j).closed.isOpen_compl) h
  refine ⟨F.sup id,fun x hx => ?_⟩
  obtain ⟨k,u,i⟩ := mem_iUnion₂.mp (t hx)
  exact (le_of_not_ge i).trans (Finset.le_sup (f := id) u)

theorem Profile.constant (a : Profile (X := X) H) (c : IsCompact K)
    (y : ℕ → X) (u : ∀ i, y i ∈ K) (U : Ultrafilter ℕ) :
    ∃ b, ∀ᶠ i in (U : Filter ℕ), H (y i) = b := by
  obtain ⟨d,l⟩ := dimension_compact c
  obtain ⟨r,k⟩ := a.levels.bounded c 0
  choose D t v using fun i => a.diagram (y i) d r (l _ (u i)) (k _ (u i))
  let b := count (limitSet U D)
  obtain ⟨n,V,w,e⟩ := a.levels.compact b c
  have j : ∀ᶠ i in (U : Filter ℕ), ∀ m ∈ Set.Iic n, count (D i) m = b m :=
    (Set.finite_Iic n).eventually_all.mpr fun m _ => limit_truncation U D t m
  refine ⟨b,?_⟩
  filter_upwards [j,limit_dominates U D t] with i p q
  apply le_antisymm
  · rw [← v]
    exact count_le q
  · apply (e _ (w (u i))).mpr
    intro m z
    rw [← v]
    exact (p m z).ge

theorem Profile.finite (a : Profile (X := X) H) (c : IsCompact K) :
    (H '' K).Finite := by
  by_contra t
  let j := Set.Infinite.natEmbedding (H '' K) t
  choose y u e using fun i => (j i).property
  obtain ⟨b,h⟩ := a.constant c y u (Ultrafilter.of atTop)
  obtain ⟨i,l⟩ := h.exists
  obtain ⟨k,m,r⟩ := (h.and ((eventually_gt_atTop i).filter_mono
    (Ultrafilter.of_le _))).exists
  exact r.ne (j.injective (Subtype.ext (((e i).symm.trans l).trans (m.symm.trans (e k)))))
end Oka.Grauert.AnalyticSpace.PrincipalParts
