/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterCurveDefinitionField

/-! Simultaneous descent of the morphism to the original affine
parameter model, together with two marked geometric points. -/
public noncomputable section
open MvPolynomial Algebra.TensorProduct
open scoped TensorProduct Classical
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k]
local notation "Ω" => Alg k

/-- The morphism to the original finite-field algebra descends as an
algebra map. Both marked sections recover the original evaluations under
the same scalar-extension isomorphism. -/
theorem parameterCurveMap_commonDefinitionField (R A : Type) [CommRing R] [CommRing A]
    [Algebra k R] [Algebra.FiniteType k R] [Algebra k A] [Algebra Ω A] [IsScalarTower k Ω A]
    [Algebra.FiniteType Ω A] (f : R →ₐ[k] A) (x y : A →ₐ[Ω] Ω) (extra : Finset Ω) :
    ∃ K : IntermediateField k Ω, FiniteDimensional k K ∧ Finite K ∧ (∀ c ∈ extra, c∈K) ∧
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra K B) (_ : IsScalarTower k K B)
        (_ : Algebra.FiniteType K B) (e : Ω ⊗[K] B ≃ₐ[Ω] A) (g : R →ₐ[k] B) (a b : B →ₐ[K] K),
        (∀ r, e (1 ⊗ₜ[K] g r)=f r) ∧
        (∀ u, x (e (1 ⊗ₜ[K] u))=algebraMap K Ω (a u)) ∧
        ∀ u, y (e (1 ⊗ₜ[K] u))=algebraMap K Ω (b u) := by
  classical
  obtain ⟨n,π,onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType k R)
  obtain ⟨K,fd,fin,coeff,B,_,_,_,e,v,a,b,hv,ha,hb⟩ := parameterCurveAlgebra_commonDefinitionField A x y
    (fun i ↦ f (π (X i))) extra
  let : Algebra k B := ((algebraMap K B).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K B := IsScalarTower.of_algebraMap_eq' rfl
  let inc := includeRight (R:=K) (A:=Ω) (B:=B)
  let βring := e.toRingHom.comp inc.toRingHom
  have scalar (c : K) : βring (algebraMap K B c)=algebraMap Ω A (algebraMap K Ω c) := by
    change e (inc (algebraMap K B c))=_
    rw [inc.commutes,IsScalarTower.algebraMap_apply K Ω (Ω ⊗[K] B)]
    exact e.commutes _
  let β : B →ₐ[k] A := { βring with
    commutes' := fun c ↦ by
      change βring (algebraMap K B (algebraMap k K c))=_
      rw [scalar,←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply] }
  have inj : Function.Injective β := e.injective.comp (includeRight_injective (algebraMap K Ω).injective)
  have same : β.comp (aeval v) = f.comp π := by
    ext i
    simp only [AlgHom.comp_apply,aeval_X]
    exact hv i
  have kill : RingHom.ker π.toRingHom ≤ RingHom.ker (aeval (R:=k) v).toRingHom := by
    intro p hp
    apply inj
    rw [map_zero]
    exact (DFunLike.congr_fun same p).trans ((congrArg f (show π p=0 from hp)).trans (map_zero f))
  let g := π.liftOfSurjective onto (aeval v) kill
  refine ⟨K,fd,fin,coeff,B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,e,g,a,b,?_,ha,hb⟩
  intro r
  obtain ⟨p,rfl⟩ := onto r
  change β (g (π p)) = _
  exact (congrArg β (π.liftOfSurjective_apply onto (aeval v) kill p)).trans (DFunLike.congr_fun same p)

end DimensionGrowth
