module

public import Oka.DimensionVanishingFinite
public import Oka.CompactSoftTopology

/-! Solving a cocycle in some neighborhood of a compact set, with Mayer–Vietoris shrinking. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan SiteSections Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M : SheafOfModules.{0} R} {U V W T : Opens X} {K L E F : Set X} {n k : ℕ}
variable (J : InjectiveResolution M)

def Near (K : Set X) (n : ℕ) : Prop :=
  ∀ (U : Opens X), K ⊆ U → ∀ x : Sec (term J (n+1)) U, action (d J (n+1)) U x = 0 →
    ∃ (V : Opens X), K ⊆ V ∧ ∃ i : V ≤ U, ∃ y, action (d J n) V y = rst _ i x

theorem near_of_basis
    (b : ∀ U : Opens X, K ⊆ U → ∃ V : Opens X, K ⊆ V ∧ V ≤ U ∧ ExactOn J V n) :
    Near J K n := by
  intro U i x hx
  obtain ⟨V,h,l,t⟩ := b U i
  exact ⟨V,h,l,t _ (by rw [action_res,hx,rst_zero])⟩

theorem near_empty (n : ℕ) : Near J ∅ n :=
  near_of_basis J fun _ _ => ⟨⊥,empty_subset _,bot_le,exact_empty _ _⟩

theorem near_union [T2Space X] (hK : IsCompact K) (hL : IsCompact L)
    (aK : Near J K (n+1)) (aL : Near J L (n+1)) (aKL : Near J (K ∩ L) n) :
    Near J (K ∪ L) (n+1) := by
  intro T h x hx
  obtain ⟨U,u,i,s,hs⟩ := aK T (subset_union_left.trans h) x hx
  obtain ⟨V,v,j,t,ht⟩ := aL T (subset_union_right.trans h) x hx
  let l : U ⊓ V ≤ U := inf_le_left
  let r : U ⊓ V ≤ V := inf_le_right
  obtain ⟨W,w,k,c,hc⟩ := aKL (U ⊓ V) (fun _ hz => ⟨u hz.1,v hz.2⟩)
    (rst _ l s - rst _ r t) (by
      rw [map_sub,action_res,action_res,hs,ht,rst_rst,rst_rst,sub_self])
  obtain ⟨P,Q,p,q,ip,iq,iw⟩ := CompactSoft.shrink hK hL u v w
  let m : P ⊓ Q ≤ P := inf_le_left
  let e : P ⊓ Q ≤ Q := inf_le_right
  obtain ⟨b,hb⟩ := module_surj (term J n) m (rst _ iw c)
  change rst (term J n) m b = rst _ iw c at hb
  let s' := rst _ ip s - action (d J n) P b
  have he : rst _ m s' = rst _ e (rst _ iq t) := by
    unfold s' rst res
    rw [map_sub]
    change rst _ m (rst _ ip s) - rst _ m (action _ _ _) = rst _ e (rst _ iq t)
    rw [← action_res,hb,action_res,hc]
    unfold rst res
    simp only [map_sub]
    change rst _ m (rst _ ip s) - (rst _ iw (rst _ k (rst _ l s)) -
      rst _ iw (rst _ k (rst _ r t))) = rst _ e (rst _ iq t)
    rw [rst_rst,rst_rst,rst_rst,rst_rst,rst_rst,rst_rst,sub_sub_cancel]
  obtain ⟨y,hy,hy'⟩ := glue_two (under (term J (n+1))) s' (rst _ iq t) he
  change rst (term J (n+1)) le_sup_left y = s' at hy
  change rst (term J (n+1)) le_sup_right y = rst _ iq t at hy'
  let g := sup_le (ip.trans i) (iq.trans j)
  refine ⟨P ⊔ Q,union_subset_union p q,g,y,eq_two (under (term J (n+2))) _ _ ?_ ?_⟩
  · change rst _ le_sup_left (action _ _ _) = rst _ (le_sup_left (b := Q)) (rst _ g x)
    rw [← action_res,hy]
    unfold s'
    rw [map_sub,action_res,hs,action_null (J.cocomplex.d_comp_d n (n+1) (n+2)),
      sub_zero,rst_rst,rst_rst]
  · change rst _ le_sup_right (action _ _ _) = rst _ (le_sup_right (a := P)) (rst _ g x)
    rw [← action_res,hy',action_res,ht,rst_rst,rst_rst]
end Oka.Grauert.DimensionVanishing
