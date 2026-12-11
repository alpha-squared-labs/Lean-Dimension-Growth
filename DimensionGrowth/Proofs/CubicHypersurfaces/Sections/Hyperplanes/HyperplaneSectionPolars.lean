/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSingularRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarTensor
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.Algebra.MvPolynomial.Funext

/-! The singular component on a complement to the section vertex and the transverse mixed polar in
the effective coordinates of the count when a maximal singular component spans a hyperplane. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

/-- Project the original spanning prime set along translations by A.
Its image on any complement is again spanning and prime, and is singular
for the cubic on that complement. -/
theorem hyperplaneSection_primeProjection {F : Poly k n} {Z : Set (Vec k n)}
    {H A : Submodule k (Vec k n)} (prime : (vanishingIdeal k Z).IsPrime)
    (span : Submodule.span k Z=H) (sing : Z⊆singularCone F)
    (translations : ∀ a∈A, ∀ x∈Z, x+a∈Z)
    (J : Vec k m →ₗ[k] Vec k n) (inj : Function.Injective J)
    (disjoint : Disjoint J.range A) (fill : J.range ⊔ A=H) :
    ∃ T : Set (Vec k m), (vanishingIdeal k T).IsPrime ∧
      Submodule.span k T=⊤ ∧ T⊆singularCone (linearPullback J F) := by
  let E := A.mkQ.comp J
  have ek : E.ker=⊥ := by
    apply bot_unique
    intro v hv
    have av : J v∈A := (Submodule.Quotient.mk_eq_zero A).mp (show A.mkQ (J v)=0 from hv)
    have zero := (Submodule.disjoint_def.mp disjoint) (J v) (LinearMap.mem_range_self J v) av
    exact inj ((show J v=0 from zero).trans J.map_zero.symm)
  obtain ⟨r,left⟩ := E.exists_leftInverse_of_injective ek
  let P := r.comp A.mkQ
  have inverse (v) : P (J v)=v := DFunLike.congr_fun left v
  have kill (v) (hv : v∈A) : P v=0 := by
    change r (A.mkQ v)=0
    rw [show A.mkQ v=0 from (Submodule.Quotient.mk_eq_zero A).mpr hv,map_zero]
  let T := P '' Z
  refine ⟨T,?_,?_,?_⟩
  · have eq : vanishingIdeal k T=(vanishingIdeal k Z).comap (linearPullback P).toRingHom := by
      ext p
      constructor
      · intro h x hx
        exact (eval_linearPullback P x p).trans (h _ ⟨x,hx,rfl⟩)
      · intro h y hy
        obtain ⟨x,hx,rfl⟩ := hy
        exact (eval_linearPullback P x p).symm.trans (h x hx)
    exact eq ▸ prime.comap _
  · change Submodule.span k (P '' Z)=⊤
    rw [←Submodule.map_span,span]
    apply top_unique
    intro v _
    refine ⟨J v,?_,inverse v⟩
    exact fill ▸ Submodule.mem_sup_left (LinearMap.mem_range_self J v)
  · rintro _ ⟨x,hx,rfl⟩
    have inH : x∈J.range ⊔ A := fill ▸ span ▸ Submodule.subset_span hx
    obtain ⟨_,⟨y,rfl⟩,a,ha,eq⟩ := Submodule.mem_sup.mp inH
    have xy : P x=y := by rw [←eq,map_add,inverse,kill _ ha,add_zero]
    have iy : J y∈Z := by
      have p := translations (-a) (A.neg_mem ha) x hx
      rwa [←eq,add_neg_cancel_right] at p
    rw [xy]
    obtain ⟨value,grad⟩ := sing iy
    apply (singular_linearPullback_iff J _ y).mpr
    exact ⟨value,fun v _ ↦ by simp [gradientAt,dot,grad]⟩

/-- Along every active section vertex direction the quadratic polar is
nonzero at every point off the spanning hyperplane. Its value there is
detected by the mixed polar with that point repeated. -/
theorem hyperplaneSection_transverseMixed [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {Z : Set (Vec k n)} {H : Submodule k (Vec k n)} (span : Submodule.span k Z=H)
    (width : finrank k H+1=n) (sing : Z⊆singularCone F) (origin : 0∈Z)
    {a z : Vec k n} (translate : ∀ x∈Z, x+a∈Z) (active : a∉vertex F) (off : z∉H) :
    cubicMixedPolar F a z z≠0 := by
  have grad (u) (hu : u∈Z) : gradientAt F u=0 := funext (sing hu).2
  have atA : a∈Z := by simpa using translate 0 origin
  have rad : H≤(hessian F a).mulVecLin.ker := by
    rw [←span]
    apply Submodule.span_le.mpr
    intro x hx
    have s := cubicGradient_add hom x a
    rw [grad _ (translate x hx),grad _ hx,grad _ atA,zero_add,add_zero,cubicHessian_mul_swap hom] at s
    exact s.symm
  intro hz
  rw [cubicMixedPolar_matrix] at hz
  change z ⬝ᵥ cubicHessianMap F a *ᵥ z=0 at hz
  rw [cubicHessianMap_apply hom] at hz
  apply active
  change polar F a=0
  apply MvPolynomial.funext
  intro x
  have zero := hyperplaneRadical_quadratic width off (hessian_isSymm F a) rad hz x
  have diag := (quadricHessian_spec (cubicPolar_homogeneous hom a)).2.2 x
  change x ⬝ᵥ cubicHessianMap F a *ᵥ x=_ at diag
  rw [cubicHessianMap_apply hom,zero] at diag
  rw [map_zero]
  exact (mul_eq_zero.mp diag.symm).resolve_left (by norm_num)

end DimensionGrowth
