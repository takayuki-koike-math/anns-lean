module

public import Oka.CoherentFiniteness
public import Oka.ConstantCoherence

/-! Extension across an annulus where the coefficients vanish. This works even if there are further components of the support outside. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
open Cech Resolution Montel SiteSections
variable {M : SheafOfModules.{0} A.R} {Z : Set X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable (g : Map A B f) (J : InjectiveResolution M) {q : ℕ}


section
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable {D L : Opens X}

theorem lift_overlap (e : D ⊔ L = ⊤) (h : ZeroOn M (D ⊓ L))
    (s : Sec (syz J q) D) : ∃ t : Sec (syz J q) ⊤, rst _ le_top t = s := by
  let i : D ⊓ L ≤ L := inf_le_right
  have lift (u : Sec (syz J q) (D ⊓ L)) : ∃ w, rst (syz J q) i w = u := by
    have hs := h.off J le_rfl u
    cases q with
    | zero => exact ⟨0,(rst_zero _ _).trans (show u = 0 from hs).symm⟩
    | succ q =>
      obtain ⟨a,ha⟩ := hs
      obtain ⟨z,hz⟩ := module_surj (term J q) i a
      change rst _ i z = a at hz
      exact ⟨action (proj J q) L z,by rw [← action_res,hz,ha]⟩
  obtain ⟨w,ew⟩ := lift (rst _ inf_le_left s)
  obtain ⟨t,ht,_⟩ := Cartan.glue_two (under (syz J q)) s w ew.symm
  exact ⟨rst _ e.ge t,by rw [rst_rst]; exact ht⟩

theorem image_off (h : ZeroOn M (pre f V)) (q : ℕ) : ZeroOn (H g.ringMap J q) V := by
  intro W i x
  choose T k ht y hy using fun p : W => lift_class g.ringMap J q x p p.property
  apply local_eq _ k (fun p hp => ⟨⟨p,hp⟩,ht ⟨p,hp⟩⟩)
  intro p
  rw [rst_zero,← hy p]
  exact global_boundary g.ringMap _ (h.off J (pre_le f ((k p).trans i)) _)
end

section
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hz : IsClosed Z) (hm : ZeroOn M ⟨Zᶜ,hz.isOpen_compl⟩)
include hm

/-- A section over an open meeting the image of the support in at most one
point has a representative from the absolute cohomology. -/
theorem image_lift (h : ∀ x ∈ Z, f x ∈ V → f x = p)
    (x : Sec (H g.ringMap J q) V) :
    ∃ t : Sec (push g.ringMap (syz J q)) ⊤,
      rst _ le_top (action (π g.ringMap J q) ⊤ t) = x := by
  let L : Opens X := ⟨{a | f a ≠ p},isClosed_singleton.isOpen_compl.preimage f.hom.continuous⟩
  have off {W : Opens Y} (i : W ≤ V) (hn : p ∉ W) : ZeroOn (H g.ringMap J q) W := by
    apply image_off
    intro T j s
    apply hm _ s
    intro a ha haz
    exact hn ((h a haz (i (j ha))) ▸ (show f a ∈ W from j ha))
  by_cases hp : p ∈ V
  · obtain ⟨W,i,hw,s,hs⟩ := lift_class g.ringMap J q x p hp
    have he : pre f W ⊔ L = ⊤ := by
      apply top_unique
      intro a _
      by_cases ha : f a = p
      · exact Or.inl (show f a ∈ W by rwa [ha])
      · exact Or.inr ha
    have ho : ZeroOn M (pre f W ⊓ L) := by
      intro T j t
      apply hm _ t
      exact fun a ha haz => (j ha).2 (h a haz (i (j ha).1))
    obtain ⟨t,ht⟩ := lift_overlap J he ho (q := q) s
    let z : Sec (push g.ringMap (syz J q)) ⊤ := t
    refine ⟨z,?_⟩
    let Q : Opens Y := V ⊓ ⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩
    let D (j : Bool) := if j then W else Q
    have ij (j : Bool) : D j ≤ V := by cases j; exact inf_le_left; exact i
    apply local_eq _ ij
    · intro y hy
      by_cases ey : y = p
      · exact ⟨true,ey.symm ▸ hw⟩
      · exact ⟨false,hy,ey⟩
    intro j
    cases j
    · have h' : ZeroOn (H g.ringMap J q) Q := off (W := Q) inf_le_left (fun a => a.2 rfl)
      exact (h' le_rfl _).trans (h' le_rfl _).symm
    · have he' : rst _ (le_top (a := W)) z = s := ht
      change rst _ i (rst _ _ _) = rst _ i x
      rw [rst_rst,← action_res,he',hs]
  · exact ⟨0,(off le_rfl hp le_rfl _).trans (off le_rfl hp le_rfl x).symm⟩

end

end Oka.Grauert
