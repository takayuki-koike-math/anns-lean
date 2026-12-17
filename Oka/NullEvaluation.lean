module

public import Oka.NullUltraClosed
public import Oka.Noetherian

/-! Realization of primes by germs of points approaching the origin. A single ultrafilter will give all equations and inequations at once. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Set Filter Metric Polynomial HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {ι : Type} {U : Ultrafilter ι} {x : ι → V}

def atFamily (hx : Tendsto x (U : Filter ι) (𝓝 0)) : HolGerm V →+* Germ (U : Filter ι) ℂ where
  toFun a := a.val.compTendsto x hx
  map_one' := rfl
  map_zero' := rfl
  map_add' := by
    rintro ⟨a,f,hf,rfl⟩ ⟨b,g,hg,rfl⟩
    rfl
  map_mul' := by
    rintro ⟨a,f,hf,rfl⟩ ⟨b,g,hg,rfl⟩
    rfl

theorem at_rep (hx : Tendsto x (U : Filter ι) (𝓝 0)) (a : HolGerm V) :
    atFamily hx a = Germ.coeRingHom (U : Filter ι) (a.representative ∘ x) := by
  change a.val.compTendsto x hx = _
  rw [← a.representative_germ]
  rfl

theorem at_zero (hx : Tendsto x (U : Filter ι) (𝓝 0)) {f : V → ℂ} (hf : AnalyticAt ℂ f 0) :
    atFamily hx (ofFun f hf) = 0 ↔ ∀ᶠ i in (U : Filter ι), f (x i) = 0 :=
  coe_zero U (f := f ∘ x)

def Realized (P : Ideal (HolGerm V)) : Prop :=
  ∃ (ι : Type) (U : Ultrafilter ι) (x : ι → V) (hx : Tendsto x (U : Filter ι) (𝓝 0)),
    ∀ a, a ∈ P ↔ atFamily hx a = 0

def All (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : Prop :=
  ∀ P : Ideal (HolGerm V), P.IsPrime → Realized P

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem along_linear (L : V ≃L[ℂ] W) (hx : Tendsto x (U : Filter ι) (𝓝 0)) (a : HolGerm W) :
    atFamily hx (linearEquiv L a) =
      atFamily ((linear_tendsto_zero L).comp hx) a := by
  obtain ⟨_,f,hf,rfl⟩ := a
  rfl

theorem transport (L : V ≃L[ℂ] W) {P : Ideal (HolGerm W)}
    (h : Realized (Ideal.comap (linearEquiv L).symm P)) : Realized P := by
  obtain ⟨ι,U,x,hx,e⟩ := h
  refine ⟨ι,U,L ∘ x,(linear_tendsto_zero L).comp hx,fun a => ?_⟩
  rw [← along_linear L hx,← e,Ideal.mem_comap,RingEquiv.symm_apply_apply]
end Oka.Nullstellensatz
