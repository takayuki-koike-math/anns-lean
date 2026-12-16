module

public import Oka.ReductionCoherence

/-! The ideal filtration terminates locally, with a common bound over a compact.
No global nilpotence exponent is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Thickening
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (D : Thickening R A)


def layer (M : SheafOfModules.{0} R) : ℕ → SheafOfModules.{0} R :=
  Nat.rec M (fun _ F => D.part F)

theorem layer_coherent (hm : Coherent R M) (k : ℕ) : Coherent R (D.layer M k) := by
  induction k with
  | zero => exact hm
  | succ n ih => exact D.part_coherent ih

theorem ann_part {a : Coeff R U} (h : ∀ (V : Opens X) (i : V ≤ U) (b : Coeff R V),
    D.map V b = 0 → ∀ s : Sec M V, (ρ R i a * b) • s = 0) (s : Sec (D.part M) U) :
    a • s = 0 := by
  apply Subtype.ext
  change a • s.val = (0 : Sec M U)
  choose V i hv t using fun x : U => (show D.member s.val from s.property) x x.property
  apply local_eq M i (fun x hx => ⟨⟨x,hx⟩,hv _⟩)
  intro x
  rw [rst_smul,rst_zero]
  have hs := t x
  generalize rst M (i x) s.val = z at hs ⊢
  induction hs using Submodule.span_induction with
  | mem _ ht =>
    obtain ⟨b,hb,y,rfl⟩ := ht
    rw [← mul_smul,h _ _ _ hb]
  | zero => exact smul_zero _
  | add _ _ _ _ h1 h2 => rw [smul_add,h1,h2,zero_add]
  | smul c v _ ih => rw [← mul_smul,D.comm _ c,mul_smul,ih,smul_zero]

theorem annihilate {a : Coeff R U} {n : ℕ} (h : Kills D.π n a) {k : ℕ} (hk : n ≤ k)
    (s : Sec (D.layer M k) U) : a • s = 0 := by
  induction n generalizing U k with
  | zero => change a = 0 at h; rw [h,zero_smul]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      exact D.ann_part (M := D.layer M k)
        (fun V i b hb t => ih (h V i b hb) (Nat.le_of_succ_le_succ hk) t) s

theorem terminal (M : SheafOfModules.{0} R) {K : Set X} (hc : IsCompact K) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ (U : Opens X), (U : Set X) ⊆ K →
      Subsingleton (Sec (D.layer M k) U) := by
  choose W hw n hn using D.nil
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun p => (W p : Set X)) (fun p => (W p).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,hw x⟩)
  refine ⟨t.sup n,fun k hk U hu => ⟨?_⟩⟩
  intro s v
  refine local_eq _ (A := fun p : t => W p.val ⊓ U) (fun _ => inf_le_right) ?_ s v ?_
  · intro x hx
    obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp (ht (hu hx))
    exact ⟨⟨p,hp⟩,hx',hx⟩
  intro p
  have hl : n p.val ≤ k := (Finset.le_sup p.property).trans hk
  have h := D.kills_res (hn p.val) (inf_le_left (b := U))
  rw [map_one] at h
  have he (w : Sec (D.layer M k) (W p.val ⊓ U)) : w = 0 := by
    simpa only [one_smul] using D.annihilate h hl w
  exact (he _).trans (he _).symm

end Oka.Stein.Thickening
