module

public import Oka.ProjectiveFamilyTruncated

/-! Arbitrarily large simultaneous defects at every early order, and exact formal comparison in all degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
variable (b : Base) (D : Set Sphere) {p : Base} {U V : Opens Total}


open FormalFibre Truncation

abbrev fullMap (N : SheafOfModules.{0} A.R) (q : ℕ) :=
  formal family N (plane.parameter b) q plane.atlas.scalars b totalAtlas (plane.only b)

theorem trunc_formal (hd : D.Finite) (r q : ℕ) :
    Function.Bijective (fullMap b (trunc b D r) q) :=
  FormalFibre.formal_functions family _ _ q _ _ totalAtlas (plane.only b)
    plane.atlas (trunc_support b D r) (trunc_coherent b D hd r)

/-- The failure of both injectivity and surjectivity persists for an
arbitrarily prescribed number of orders, with arbitrarily prescribed
positive dimension, even though the limit comparison is an isomorphism. -/
theorem arbitrary_delay (r k : ℕ) (hr : 1 < r) (hk : 0 < k) :
    ∃ N : SheafOfModules.{0} A.R, Coherent A.R N ∧ ProperSupport π N ∧
      ¬ Parameter.Regular family N (plane.parameter b) ∧
      (∀ n, 0 < n → n < r →
        loss b N n = k ∧ missing b N n = k ∧
        ¬ Function.Injective (specialization b N n) ∧
        ¬ Function.Surjective (specialization b N n)) ∧
      (∀ n ≥ r, Function.Bijective (specialization b N n)) ∧
      ∀ q, Function.Bijective (fullMap b N q) := by
  have hi := Set.infinite_range_of_injective (phi_open false).injective
  obtain ⟨F,_,hF⟩ := hi.exists_subset_card_eq (k+1)
  let E := (F : Set Sphere)
  have hd : E.Finite := F.finite_toSet
  have he : E.Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  have hn : E.ncard = k+1 := (ncard_coe_finset F).trans hF
  let N := trunc b E r
  have h (n : ℕ) (hp : 0 < n) (hl : n < r) :
      loss b N n = k ∧ missing b N n = k ∧
        ¬ Function.Injective (specialization b N n) ∧
        ¬ Function.Surjective (specialization b N n) := by
    have e := trunc_defects b E hd he hp hl
    rw [hn,Nat.add_sub_cancel] at e
    exact ⟨e.1,e.2,failure family N _ 0 _ b totalAtlas (plane.only b)
      (n := n) (hk.trans_eq e.1.symm) (hk.trans_eq e.2.symm)⟩
  refine ⟨N,trunc_coherent b E hd r,trunc_support b E r,?_,h,
    fun _ hn => trunc_iso b E r hn,trunc_formal b E hd r⟩
  intro hw
  exact (h 1 Nat.one_pos hr).2.2.1 (exact_level family N _ 0 _ b totalAtlas (plane.only b) hw 1).inj

end Oka.Grauert.ProjectiveFamily
