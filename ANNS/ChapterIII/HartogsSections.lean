module

public import ANNS.ChapterIII.HartogsTranslatedBall
public import ANNS.ChapterIII.HartogsExample
public import ANNS.ChapterIII.ProductRelations

/-! # ANNS III.2.147. Restriction of global sections of the structure sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open Complex Set Filter Metric Oka.Cauchy
open scoped Topology Classical
namespace ANNS.ChapterIII.Hartogs.Figure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set (E × ℂ)} {f : E × ℂ → ℂ} {D : Set E} {p : E × ℂ} {z : E} {w : ℂ}
    {r s R ρ σ : ℝ}

open ComplexTangent FubiniStudy ComplexGeometry
variable {n : ℕ}

open TopologicalSpace Holomorphic Oka.AnalyticSheaf Coherence
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {B W : Opens V}

abbrev Sec (B : Opens V) := Coeff (sheaf B) ⊤

def read (s : Sec B) := functionOfSection B ⊤ (E := V) s

theorem read_good (s : Sec B) : AnalyticOnNhd ℂ (read s) B := by
  have h := functionOfSection_analytic B ⊤ s
  rw [ambientOpen_top] at h
  exact h

omit [FiniteDimensional ℂ V] in
theorem read_value (s : Sec B) (x : B) :
    read s x = sectionValue (D := B) (U := ⊤) (E := V) ⟨x,trivial⟩ s :=
  functionOfSection_value B ⊤ s ⟨x,trivial⟩

omit [FiniteDimensional ℂ V] in
theorem read_global (g : V → ℂ) (hg : AnalyticOnNhd ℂ g B) :
    EqOn (read (global B g hg)) g B := fun x hx => read_value _ ⟨x,hx⟩

omit [FiniteDimensional ℂ V] in
theorem read_ext {s t : Sec B} (h : EqOn (read s) (read t) B) : s = t := by
  apply section_ext_value
  intro x
  exact (read_value s x.val).symm.trans ((h x.val.property).trans (read_value t x.val))

def restrictTo (i : W ≤ B) : Sec B →+* Sec W where
  toFun s := global W (read s) ((read_good s).mono i)
  map_zero' := by
    apply section_ext_value
    intro x
    exact (read_value 0 (B:=B) ⟨x.val,i x.val.property⟩).trans
      ((map_zero _).trans (map_zero _).symm)
  map_one' := by
    apply section_ext_value
    intro x
    exact (read_value 1 (B:=B) ⟨x.val,i x.val.property⟩).trans
      ((map_one _).trans (map_one _).symm)
  map_add' s t := by
    apply section_ext_value
    intro x
    let y : B := ⟨x.val,i x.val.property⟩
    let e := sectionValue (D:=B) (U:=⊤) (E:=V) ⟨y,trivial⟩
    rw [map_add]
    exact (read_value (s+t) y).trans ((map_add e s t).trans
      (congrArg₂ (· + ·) (read_value s y) (read_value t y)).symm)
  map_mul' s t := by
    apply section_ext_value
    intro x
    let y : B := ⟨x.val,i x.val.property⟩
    let e := sectionValue (D:=B) (U:=⊤) (E:=V) ⟨y,trivial⟩
    rw [map_mul]
    exact (read_value (s*t) y).trans ((map_mul e s t).trans
      (congrArg₂ (· * ·) (read_value s y) (read_value t y)).symm)

theorem read_restrict (i : W ≤ B) (s : Sec B) :
    EqOn (read (restrictTo i s)) (read s) W :=
  read_global _ ((read_good s).mono i)

def restrictionIso (i : W ≤ B)
    (h : ∀ f : V → ℂ, AnalyticOnNhd ℂ f W → ExtendsUniquely f W B) :
    Sec B ≃+* Sec W := by
  refine RingEquiv.ofBijective (restrictTo i) ⟨?_,?_⟩
  · intro s t he
    obtain ⟨F,_,_,hu⟩ := h _ ((read_good t).mono i)
    have e : EqOn (read s) (read t) W := (read_restrict i s).symm.trans
      (by rw [he]; exact read_restrict i t)
    exact read_ext ((hu _ (read_good s) e).trans (hu _ (read_good t) (fun _ _ => rfl)).symm)
  intro s
  obtain ⟨F,hF,he,_⟩ := h _ (read_good s)
  exact ⟨global B F hF,read_ext ((read_restrict i _).trans
    (((read_global _ hF).mono i).trans he))⟩

abbrev bidiscOpen : Opens (ℂ × ℂ) := ⟨bidisc,isOpen_ball.prod isOpen_ball⟩
abbrev figureOpen (r s : ℝ) : Opens (ℂ × ℂ) := ⟨figure r s,figure_open⟩

def example_2_147_sections (hr : 0 < r) (hr' : r < 1) (hs : s < 1) :
    Sec bidiscOpen ≃+* Sec (figureOpen r s) := by
  refine restrictionIso (subset_bidisc hr') ?_
  intro f hf
  obtain ⟨F,hF,he,_,hu⟩ := example_2_147 hr hr' hs hf
  exact ⟨F,hF,he,hu⟩

abbrev ballOpen (c : H n) (R : ℝ) : Opens (H n) :=
  ⟨euclideanBall c R,isOpen_lt
    (smooth_sq.continuous.comp (continuous_id.sub continuous_const)) continuous_const⟩

def kugelsatz_sections {K : Set (H n)} {c : H n}
    (hn : 2 ≤ n) (hR : 0 < R) (hk : IsCompact K) (hs : K ⊆ euclideanBall c R)
    (hd : IsPreconnected (euclideanBall c R \ K)) :
    Sec (ballOpen c R) ≃+* Sec (⟨euclideanBall c R \ K,
      (ballOpen c R).isOpen.sdiff hk.isClosed⟩ : Opens (H n)) :=
  restrictionIso (fun _ hx => hx.1) (fun _ => kugelsatz hn hR hk hs hd)

end ANNS.ChapterIII.Hartogs.Figure