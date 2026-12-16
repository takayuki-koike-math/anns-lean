module

public import Oka.Shift
public import Oka.DerivedPush

/-! Descent of cohomological vanishing along the direct image for closed maps with finite fibres.
Only separation of points in the source is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
open Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F G : AbSheaf X} {f : TopCat.of X ⟶ TopCat.of Y}


theorem inj_flasque (F : AbSheaf X) [Injective F] : TopCat.Sheaf.IsFlasque F where
  epi {_ _} i := (AddCommGrpCat.epi_iff_surjective _).mpr (injective_surj F i.unop.le)

theorem flasque_acyclic (n : ℕ) (hF : TopCat.Sheaf.IsFlasque F) :
    Subsingleton (F.H (n+1)) := by
  induction n generalizing F with
  | zero =>
    apply vanish_one
    exact (AddCommGrpCat.epi_iff_surjective _).mp
      (TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := ⊤) (step_exact F))
  | succ n ih =>
    have h₂ : TopCat.Sheaf.IsFlasque (step F).X₂ := inj_flasque (Injective.under F)
    exact shift_vanish F _ (ih (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (step_exact F)))

abbrev directAb (f : TopCat.of X ⟶ TopCat.of Y) : AbSheaf X ⥤ AbSheaf Y :=
  (Opens.map f).sheafPushforwardContinuous AddCommGrpCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

theorem push_flasque (f : TopCat.of X ⟶ TopCat.of Y) (h : TopCat.Sheaf.IsFlasque F) :
    TopCat.Sheaf.IsFlasque ((directAb f).obj F) where
  epi {_ _} i := h.epi ((Opens.map f).op.map i)

variable [T2Space X]

theorem directAb_epi (h : FiniteOver f) (a : F ⟶ G) (ha : Epi a) :
    Epi ((directAb f).map a) := by
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi,TopCat.Presheaf.isLocallySurjective_iff]
  intro U s y hy
  change ASec G (pre f U) at s
  choose A i hx t ht using fun x : Fiber f y => aa_lift a ha s x
    (show x.val ∈ pre f U by change f x.val ∈ U; rw [x.property]; exact hy)
  obtain ⟨V,j,hyV,B,hB,hV,hc,hd⟩ := h.shrink hy A hx
  obtain ⟨z,hz⟩ := rr_glue F B hV hc (fun x => rr F (hB x) (t x)) (by
    intro x x' P a b
    by_cases he : x = x'
    · subst x'
      rfl
    · exact rr_eq F (fun _ : Empty => P) (fun _ => le_rfl)
        (fun p hp => (he (hd x x' p (a hp) (b hp))).elim) _ _ (fun e => e.elim))
  refine ⟨V,j,⟨z,?_⟩,hyV⟩
  change aa a (pre f V) z = rr G (pre_le f j) s
  apply rr_eq G B hV hc
  intro x
  rw [rr_aa,hz,← rr_aa,ht,rr_rr,rr_rr]

theorem directAb_exact (h : FiniteOver f) {S : ShortComplex (AbSheaf X)} (hs : S.ShortExact) :
    (S.map (directAb f)).ShortExact := by
  have hm := hs.mono_f
  exact ShortComplex.ShortExact.mk'
    (hs.exact.map_of_mono_of_preservesKernel (directAb f) hm inferInstance)
    (inferInstanceAs (Mono ((directAb f).map S.f))) (directAb_epi h S.g hs.epi_g)

theorem finite_vanish (h : FiniteOver f) (n : ℕ)
    (hv : Subsingleton (((directAb f).obj F).H (n+1))) : Subsingleton (F.H (n+1)) := by
  induction n generalizing F with
  | zero =>
    apply vanish_one
    have hsurj := lift_of_vanish (directAb_exact h (step_exact F)) hv
    exact hsurj
  | succ n ih =>
    apply shift_vanish
    apply ih
    let S := (step F).map (directAb f)
    have hs : S.ShortExact := directAb_exact h (step_exact F)
    have hi : Subsingleton (S.X₂.H (n+1)) :=
      flasque_acyclic n (push_flasque f (inj_flasque (Injective.under F)))
    constructor
    intro a b
    obtain ⟨x,rfl⟩ := Sheaf.H.longSequence_exact₃ hs a rfl (hv.elim _ _)
    obtain ⟨y,rfl⟩ := Sheaf.H.longSequence_exact₃ hs b rfl (hv.elim _ _)
    rw [hi.elim x y]

end Oka.Cartan
