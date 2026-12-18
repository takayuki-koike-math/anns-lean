module

public import ANNS.Riemann.PlaneTiling

/-! # Where three tiles can meet

A point off the vertical cuts can border two different gaps only along
a shared graph. It is then interior to their union. Over a cut but away
from the drawing there can be at most one gap on each side.
-/

public section
open Set
namespace ANNS.Riemann.Drawing

variable {S U V W Z : Set (ℝ × ℝ)} (d : Drawing S)
  {p : ℝ × ℝ} {a b c e : ℝ} {f g u v : ℝ → ℝ}

private theorem nonsplit (h : Consecutive d.cuts a b) (k : Consecutive d.cuts c e)
    (hx : p.1 ∈ Icc a b) (hy : p.1 ∈ Icc c e) (hn : p.1 ∉ d.cuts) :
    (a,b) = (c,e) := by
  by_contra hne
  have hxa := hx.1.lt_of_ne (fun he => hn (he ▸ h.left_mem))
  have hxb := hx.2.lt_of_ne (fun he => hn (he.symm ▸ h.right_mem))
  rcases h.ordered k hne with ho | ho
  · exact hxb.not_ge (ho.trans hy.1)
  · exact hxa.not_ge (hy.2.trans ho)

private theorem tiles_inner (hv : V ∈ d.tiles U) (hw : W ∈ d.tiles U)
    (hne : V ≠ W) (hp : p ∈ closure V) (hq : p ∈ closure W)
    (hn : p.1 ∉ d.cuts) : p ∈ interior (closure V ∪ closure W) := by
  obtain ⟨a,b,f,g,h,hf,rfl⟩ := d.mem_tiles_iff.mp hv
  obtain ⟨c,e,u,v,k,hu,rfl⟩ := d.mem_tiles_iff.mp hw
  rw [hf.1.toIsGraphBand.closure_openBand] at hp ⊢
  rw [hu.1.toIsGraphBand.closure_openBand] at hq ⊢
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (d.nonsplit (p := p) h k hp.1 hq.1 hn)
  exact hf.1.mem_interior_union hu.1 (d.active_slab Subset.rfl h) hne hp hq
    ⟨hp.1.1.lt_of_ne fun he => hn (he ▸ h.left_mem),
     hp.1.2.lt_of_ne fun he => hn (he.symm ▸ h.right_mem)⟩

theorem finite_boundary_pair (hf : frontier U ⊆ S)
    (hv : V ∈ d.tiles U) (hw : W ∈ d.tiles U) (hne : V ≠ W) :
    (closure V ∩ closure W ∩ frontier (closure U)).Finite := by
  apply (d.finite_inter_verticals d.cuts d.finite_cuts).subset
  rintro p ⟨⟨hp,hq⟩,hb⟩
  have hs : p ∈ frontier U := by
    rw [frontier,closure_closure] at hb
    exact ⟨hb.1, fun hu => hb.2 (interior_mono subset_closure hu)⟩
  refine ⟨hf hs, ?_⟩
  by_contra hn
  exact hb.2 (interior_mono (union_subset (closure_mono (d.tile_subset hv))
    (closure_mono (d.tile_subset hw))) (d.tiles_inner hv hw hne hp hq hn))

private theorem same_side (h : Consecutive d.cuts a b) (k : Consecutive d.cuts c e)
    (hf : SlabGap a b (d.active a b) f g) (hu : SlabGap c e (d.active c e) u v)
    (hne : openBand a b f g ≠ openBand c e u v) (hp : p ∈ Band a b f g)
    (hq : p ∈ Band c e u v) (hs : p ∉ S) :
    b ≤ c ∨ e ≤ a := by
  by_cases hab : (a,b) = (c,e)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab
    exfalso
    have hmem {j} (hj : j ∈ d.active a b) (he : p.2 = j p.1) : False := by
      apply hs
      have h0 := d.active_subset hj hp.1
      rwa [← he, Prod.mk.eta] at h0
    rcases hf.trichotomy hu (d.active_slab Subset.rfl h) with hgu | hvf | ⟨he,he'⟩
    · exact hmem hf.upper_mem (le_antisymm hp.2.2 ((hgu _ hp.1).trans hq.2.1))
    · exact hmem hu.upper_mem (le_antisymm hq.2.2 ((hvf _ hp.1).trans hp.2.1))
    · apply hne
      ext q
      change q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo (f q.1) (g q.1) ↔
        q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo (u q.1) (v q.1)
      apply and_congr_right
      intro hq
      rw [he (Ioo_subset_Icc_self hq),he' (Ioo_subset_Icc_self hq)]
  exact h.ordered k hab

theorem finite_triple (hv : V ∈ d.tiles U) (hw : W ∈ d.tiles U) (hz : Z ∈ d.tiles U)
    (hvw : V ≠ W) (hvz : V ≠ Z) (hwz : W ≠ Z) :
    (closure V ∩ closure W ∩ closure Z).Finite := by
  apply (d.finite_inter_verticals d.cuts d.finite_cuts).subset
  rintro p ⟨⟨hp,hq⟩,hr⟩
  constructor
  · by_contra hs
    obtain ⟨a,b,f,g,h,hf,rfl⟩ := d.mem_tiles_iff.mp hv
    obtain ⟨c,e,u,v,k,hu,rfl⟩ := d.mem_tiles_iff.mp hw
    obtain ⟨l,m,w,z,q,hw',rfl⟩ := d.mem_tiles_iff.mp hz
    rw [hf.1.toIsGraphBand.closure_openBand] at hp
    rw [hu.1.toIsGraphBand.closure_openBand] at hq
    rw [hw'.1.toIsGraphBand.closure_openBand] at hr
    have h1 := d.same_side h k hf.1 hu.1 hvw hp hq hs
    have h2 := d.same_side h q hf.1 hw'.1 hvz hp hr hs
    have h3 := d.same_side k q hu.1 hw'.1 hwz hq hr hs
    have h4 : a ≤ p.1 ∧ p.1 ≤ b := hp.1
    have h5 : c ≤ p.1 ∧ p.1 ≤ e := hq.1
    have h6 : l ≤ p.1 ∧ p.1 ≤ m := hr.1
    have hab := h.lt
    have hce := k.lt
    have hlm := q.lt
    grind
  · by_contra hn
    have hi := d.tiles_inner hv hw hvw hp hq hn
    have hdis : Z ⊆ (interior (closure V ∪ closure W))ᶜ := by
      intro z hzm hm
      rcases interior_subset hm with hV | hW
      · exact disjoint_left.mp ((d.tiles_disjoint hv hz hvz).closure_left
          (d.tile_disc_domain hz).1) hV hzm
      · exact disjoint_left.mp ((d.tiles_disjoint hw hz hwz).closure_left
          (d.tile_disc_domain hz).1) hW hzm
    exact (closure_minimal hdis isOpen_interior.isClosed_compl hr) hi

end ANNS.Riemann.Drawing
