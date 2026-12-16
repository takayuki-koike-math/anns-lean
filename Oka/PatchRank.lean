module

public import Oka.MatrixSplit
public import Oka.PatchInduction

/-! Induction with matrix splitting and a strict drop in real dimension at each seam. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]


variable {A B K : Set V} {R : Axes V}

def differences (K : Set V) := {z : V | ∃ x ∈ K, ∃ y ∈ K, z = x - y}

def height (K : Set V) := Module.finrank ℝ (Submodule.span ℝ (differences K))

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem diff_mono (h : A ⊆ B) : differences A ⊆ differences B := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨x,h hx,y,h hy,rfl⟩

theorem height_mono (h : A ⊆ B) : height A ≤ height B :=
  Submodule.finrank_mono (Submodule.span_mono (diff_mono h))

theorem height_cut (i : R.idx) (u v : ℂ) {x y : V} (hx : x ∈ K) (hy : y ∈ K)
    (hs : (R.level i u v x).im < 0) (ht : 0 < (R.level i u v y).im) :
    height (cut K (R.level i u v)) < height K := by
  let l : V →ₗ[ℝ] ℝ := (imCLM.comp ((u • R.l i).restrictScalars ℝ)).toLinearMap
  have he (z : V) : (R.level i u v z).im = l z - v.im := sub_im _ _
  have hl : Submodule.span ℝ (differences (cut K (R.level i u v))) ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,⟨_,ha⟩,b,⟨_,hb⟩,rfl⟩
    rw [he] at ha hb
    change l (a-b) = 0
    rw [map_sub]
    linarith
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (Submodule.span_mono (diff_mono (fun _ hz => hz.1))) ?_
  intro h
  rw [h] at hl
  have hh : x-y ∈ LinearMap.ker l := hl (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)
  rw [LinearMap.mem_ker,map_sub] at hh
  rw [he] at hs ht
  linarith

omit [FiniteDimensional ℂ V] in
theorem Axes.straight (i : R.idx) (u v : ℂ) : Straight (R.level i u v) := by
  intro x y a b hab
  have he : (a:ℂ) + b = 1 := by exact_mod_cast hab
  simp only [level,← Complex.coe_smul,map_add,map_smul,smul_eq_mul]
  linear_combination v * he

omit [FiniteDimensional ℂ V] in
theorem Axes.replace (i : R.idx) (u v : ℂ) (hu : u ≠ 0) (x : V) (t : ℂ) :
    R.level i u v (shifted (u⁻¹ • R.e i) (R.level i u v) x t) = t := by
  simp only [shifted,level,map_add,map_smul,R.self,smul_eq_mul,mul_one]
  field_simp
  ring

theorem Brick.divide (h : Brick R K) (hn : ¬ K.Subsingleton) :
    ∃ A B, Brick R A ∧ Brick R B ∧ A ⊂ K ∧ B ⊂ K ∧ A ∪ B = K ∧
      MatrixSplits A B ∧ height (A ∩ B) < height K := by
  obtain ⟨x,hx,y,hy,hxy⟩ := not_subsingleton_iff.mp hn
  obtain ⟨i,u,v,hu,hx',hy'⟩ := R.separate hxy
  let z := R.level i u v
  obtain ⟨ha,hb⟩ := h.half i u v
  have he : above K z ∪ below K z = K := by
    ext p
    exact ⟨fun h' => h'.elim And.left And.left,fun hp =>
      (le_total 0 (z p).im).imp (And.intro hp) (And.intro hp)⟩
  refine ⟨_,_,ha,hb,⟨fun _ h => h.1,fun k => hx'.not_ge (k hx).2⟩,
    ⟨fun _ h => h.1,fun k => hy'.not_ge (k hy).2⟩,he,?_,?_⟩
  · have hf : Brick R (cut K z) := by rw [← cut_eq]; exact ha.inter hb
    have hne : (cut K z).Nonempty := by
      have hc : Continuous (fun p => (z p).im) :=
        continuous_im.comp (continuous_iff_continuousAt.mpr fun p => (R.level_hol i u v p).continuousAt)
      obtain ⟨p,hp,hz⟩ := h.convex.isPreconnected.intermediate_value hx hy hc.continuousOn
        (show (0:ℝ) ∈ Icc (z x).im (z y).im from ⟨hx'.le,hy'.le⟩)
      exact ⟨p,hp,hz⟩
    intro I J _ _
    refine SlicePair.matrix (I := I) (J := J) ?_ ha.compact hb.compact (he.symm ▸ h.convex)
    apply pair_slice h.compact (R.level_hol i u v) (R.straight i u v)
      (R.replace i u v hu) hne hf.convex
    intro p hp q hq
    rw [R.shift_eq i u v hu]
    exact ⟨h.mix i p hp q hq.1,by rw [R.level_mix,ite_eq_left rfl]; exact hq.2⟩
  · rw [cut_eq]
    exact height_cut i u v hx hy hx' hy'

theorem Brick.patch (hK : Brick R K) (P : Set V → Prop)
    (pt : ∀ S ⊆ K, S.Subsingleton → P S)
    (near : ∀ S ⊆ K, Brick R S → P S → ∃ U, IsOpen U ∧ S ⊆ U ∧ ∀ T ⊆ U, P T)
    (join : ∀ A ⊆ K, ∀ B ⊆ K, Brick R A → Brick R B →
      Brick R (A ∪ B) → MatrixSplits A B → height (A ∩ B) < height K → P A → P B → P (A ∪ B)) : P K := by
  by_contra hn
  let bad := {s : Set V | Brick R s ∧ s ⊆ K ∧ ¬ P s}
  have step : ∀ C ⊆ bad, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ t ∈ bad, ∀ s ∈ C, t ⊆ s := by
    intro C hc hd he
    have hh := Brick.chain he (R := R) (fun t ht => (hc ht).1)
    have hs : ⋂₀ C ⊆ K := (sInter_subset_of_mem he.choose_spec).trans (hc he.choose_spec).2.1
    refine ⟨_,⟨hh,hs,?_⟩,fun _ h => sInter_subset_of_mem h⟩
    intro hP
    obtain ⟨U,ho,hu,hp⟩ := near _ hs hh hP
    obtain ⟨t,ht,htu⟩ := narrow he hd (fun _ h => (hc h).1.compact) ho hu
    exact (hc ht).2.2 (hp t htu)
  obtain ⟨s,hs,hm⟩ := zorn_superset_nonempty bad step K ⟨hK,Subset.rfl,hn⟩
  have hh : Brick R s := hm.prop.1
  have hfail : ¬ P s := hm.prop.2.2
  obtain ⟨A,B,ha,hb,has,hbs,he,hsp,hl⟩ := hh.divide (fun h => hfail (pt s hs h))
  have ok (t) (ht : Brick R t) (hts : t ⊂ s) : P t := by
    by_contra h
    exact hts.2 (hm.le_of_le ⟨ht,hts.1.trans hs,h⟩ hts.1)
  apply hfail
  rw [← he]
  exact join A (has.1.trans hs) B (hbs.1.trans hs) ha hb (he.symm ▸ hh)
    hsp (hl.trans_le (height_mono hs)) (ok _ ha has) (ok _ hb hbs)


end Oka.Cartan
