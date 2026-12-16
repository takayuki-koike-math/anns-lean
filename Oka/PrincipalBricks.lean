module

public import Oka.LocalEquation

/-! Triviality of locally principal reduced ideals on convex compact bricks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W : Opens D} {F : AbSheaf D}


variable {Z : Set V} {d b : V → ℂ}

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem paste (ha : IsCompact A) (hb : IsCompact B)
    (he : ∀ x ∈ A ∩ B, d =ᶠ[𝓝 x] b) :
    ∃ f : V → ℂ, (∀ x ∈ A, d =ᶠ[𝓝 x] f) ∧ (∀ x ∈ B, b =ᶠ[𝓝 x] f) := by
  let T := (⊤ : Opens V)
  let G := inside T {y | d y = b y}
  have hg : A ∩ B ⊆ region G := inside_near (fun _ _ => trivial) he
  obtain ⟨P,Q,hp,hq,_,_,l⟩ := shrink_overlap (D := T) (U := ⊤) (W := ⊤) ha hb
    (by rw [region_top]; exact fun _ _ => trivial) (by rw [region_top]; exact fun _ _ => trivial) hg
  refine ⟨fun y => if y ∈ region P then d y else b y,?_,?_⟩
  · intro x hx
    filter_upwards [(region_open P).mem_nhds (hp hx)] with y hy
    exact (ite_eq_left hy).symm
  · intro x hx
    filter_upwards [(region_open Q).mem_nhds (hq hx)] with y hy
    split
    · rename_i h
      have h' := region_mono l (show y ∈ region (P ⊓ Q) by rw [region_inf]; exact ⟨h,hy⟩)
      exact (show d y = b y from region_inside T _ h').symm
    · rfl

omit [FiniteDimensional ℂ V] in
theorem Equation.adjust (hd : Equation Z A d) (hb : AnalyticOnNhd ℂ b A)
    (hn : ∀ x, b x ≠ 0) {f : V → ℂ} (h : ∀ x ∈ A, (fun y => d y * b y) =ᶠ[𝓝 x] f) :
    Equation Z A f := by
  intro x hx
  filter_upwards [hd x hx,(hb x hx).eventually_analyticAt,(h x hx).eventually_nhds]
    with y hy hy' he
  exact (hy.mul hy' (hn y)).congr he

omit [FiniteDimensional ℂ V] in
theorem Equation.join (ha : Brick R A) (hb : Brick R B) (hs : Splits A B)
    (h : Equation Z A d) (k : Equation Z B b) : ∃ f, Equation Z (A ∪ B) f := by
  have hu (x : V) (hx : x ∈ A ∩ B) :=
    ratio_near (h x hx.1) (k x hx.2).self_of_nhds.hol (k x hx.2).self_of_nhds.zero
  obtain ⟨g,l,hg,hl,ng,nl,he⟩ := split_unit (ha.inter hb).compact (ha.inter hb).convex hs
    (f := ratio d b) (fun x hx => (hu x hx).1)
      (fun x hx => ratio_ne (h x hx.1) (k x hx.2).self_of_nhds)
  have he' : ∀ x ∈ A ∩ B, (fun y => d y * g y) =ᶠ[𝓝 x] (fun y => b y * l y) := by
    intro x hx
    filter_upwards [he x hx,(hu x hx).2] with y hy hy'
    rw [hy',mul_assoc,hy]
  obtain ⟨f,hf,hf'⟩ := paste ha.compact hb.compact he'
  refine ⟨f,?_⟩
  rintro x (hx|hx)
  · exact h.adjust hg ng hf x hx
  · exact k.adjust hl nl hf' x hx

def LocallyPrincipal (D : Opens V) (Z : Set V) : Prop :=
  ∀ x ∈ D, ∃ d : V → ℂ, ∀ᶠ y in 𝓝 x, EquationAt Z d y

theorem LocallyPrincipal.principal (R : Axes V) (h : LocallyPrincipal D Z) :
    PrincipalBricks R D Z := by
  intro K hk hD
  suffices ∃ d, Equation Z K d from this.imp (fun _ hd => Equation.generates hd)
  apply hk.induct (fun A => ∃ d, Equation Z A d)
  · intro A ha he
    rcases A.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · exact ⟨fun _ => 1,by simp [Equation]⟩
    obtain ⟨d,hd⟩ := h p (hD (ha hp))
    exact ⟨d,fun x hx => he hp hx ▸ hd⟩
  · rintro A _ _ ⟨d,hd⟩
    exact ⟨interior {x | EquationAt Z d x},isOpen_interior,
      fun x hx => mem_interior_iff_mem_nhds.mpr (hd x hx),
      fun _ h' => ⟨d,fun _ hx => mem_interior_iff_mem_nhds.mp (h' hx)⟩⟩
  · rintro A _ B _ ha hb _ hs ⟨d,hd⟩ ⟨b,he⟩
    exact Equation.join ha hb hs hd he

theorem locallyPrincipal_vanishing (E : Exhaustion R D) (Z : Set D)
    (h : LocallyPrincipal D (AnalyticSheaf.ambientSubset D Z)) (n : ℕ) :
    Subsingleton ((I D Z).H (n+1)) :=
  ideal_vanishing E Z (h.principal R) n

end Oka.Cartan
