module

public import Oka.ModuleStalk

/-! Two successive finite obstructions for reduction modulo a single function. The ambient cochain spaces need not be finite. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AtPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R E H L X T Q : Type} [Ring R] [IsNoetherianRing R]
  [AddCommGroup E] [AddCommGroup H] [AddCommGroup L] [AddCommGroup X] [AddCommGroup T]
  [AddCommGroup Q] [Module R E] [Module R H] [Module R L] [Module R X] [Module R T] [Module R Q]


theorem fg_range (u : E →ₗ[R] H) (v : E →ₗ[R] L) (hv : (⊤ : Submodule R L).FG)
    {Z : Submodule R H} (hz : Z.FG) (e : ∀ x, v x = 0 → u x ∈ Z) :
    (LinearMap.range u).FG := by
  let w := u.prod v
  have hw : w.range.FG := by
    apply Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.snd R H L)
    · exact hv.of_le le_top
    apply (hz.map (LinearMap.inl R H L)).of_le
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    have hx' : v x = 0 := hx
    exact ⟨u x,e x hx',Prod.ext rfl hx'.symm⟩
  have g := hw.map (LinearMap.fst R H L)
  rw [← LinearMap.range_comp] at g
  exact g

/-- A cycle x represents a class in H. First map it to Q, the cohomology
of the quotient complex. For a class mapping to zero, use x = z w up to
a boundary. The differential of w then comes from a cycle t with coefficients
in the kernel of z. Its class in T is the second obstruction. -/
theorem finite_obstructions {A D : Type} [AddCommGroup A] [AddCommGroup D]
    [Module R A] [Module R D] (u : E →ₗ[R] H) (v : E →ₗ[R] Q)
    (j : E →ₗ[R] X) (z : X →ₗ[R] X) (d : X →ₗ[R] D)
    (i : A →ₗ[R] D) (c : A →ₗ[R] T)
    (hu : Function.Surjective u) (hq : (⊤ : Submodule R Q).FG) (ht : (⊤ : Submodule R T).FG)
    (h₁ : ∀ x, v x = 0 → ∃ y w t, u y = u x ∧ j y = z w ∧ d w = i t)
    (h₂ : ∀ y w t, j y = z w → d w = i t → c t = 0 → u y = 0) :
    (⊤ : Submodule R H).FG := by
  let P : Submodule R (E × X × A) :=
    { carrier := {p | j p.1 = z p.2.1 ∧ d p.2.1 = i p.2.2}
      zero_mem' := by simp
      add_mem' := by
        rintro ⟨x,y,t⟩ ⟨x',y',t'⟩ ⟨h,g⟩ ⟨h',g'⟩
        exact ⟨by change j (x+x') = z (y+y'); rw [map_add,map_add,h,h'],
          by change d (y+y') = i (t+t'); rw [map_add,map_add,g,g']⟩
      smul_mem' := by
        rintro r ⟨x,y,t⟩ ⟨h,g⟩
        exact ⟨by change j (r • x) = z (r • y); rw [map_smul,map_smul,h],
          by change d (r • y) = i (r • t); rw [map_smul,map_smul,g]⟩ }
  let f : P →ₗ[R] H := u.comp ((LinearMap.fst _ _ _).comp P.subtype)
  let g : P →ₗ[R] T := c.comp ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp P.subtype))
  have hf : f.range.FG := fg_range f g ht (Z := ⊥) Submodule.fg_bot
    (fun p hp => h₂ _ _ _ p.property.1 p.property.2 hp)
  rw [← LinearMap.range_eq_top.mpr hu]
  apply fg_range u v hq hf
  intro x hx
  obtain ⟨y,w,t,he,hy,hw⟩ := h₁ x hx
  exact ⟨⟨(y,w,t),hy,hw⟩,he⟩

end Oka.Grauert.AtPoint
