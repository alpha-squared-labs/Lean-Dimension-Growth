/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorOrthogonality
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorFrequency
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeKernelVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible

/-! On a unit-slope chart of the frequency space the finite-coefficient
kernel kills any constructible sheaf pulled back from the other coordinates. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {m : ℕ}
    (v : Fin m → R) (c : R) (i : Fin m)
local notation "P" => (∑ j : Fin m,MvPolynomial.X j * MvPolynomial.C (v j)) + MvPolynomial.C c
local notation "A" => MvPolynomial {j : Fin m // j ≠ i} R
local notation "V" => Spec (.of (Poly R m))
local notation "W" => Spec (.of (A))
local notation "T" => Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (P)).toRingHom)
local notation "π" => affineLineStructureMap k

/-- With one invertible slope, the map to the affine line given by the actual
phase is a Cartesian polynomial line over all remaining variables. -/
theorem vectorPhase_lineOver (unit : IsUnit (v i)) :
    ∃ p : (V) ⟶ (W), IsPullback (T) p (π) (Spec.algebraMap k (A)) ∧
      p ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* (A))) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* Poly R m)) := by
  obtain ⟨e,coeff,root⟩ := vectorPhase_coordinate v c i unit
  let a := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso a := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)))
  let q := EndpointOrthogonality.standardCompactLineProjection (A)
  let b := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k (A))))
  have sq : IsPullback b q (π) (Spec.algebraMap k (A)) := TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial k (A)
  have eq : a ≫ b = (T) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro x
      change e (Polynomial.map (algebraMap k (A)) (Polynomial.C x)) = Polynomial.aeval (R := k) (P) (Polynomial.C x)
      rw [Polynomial.map_C,Polynomial.aeval_C]
      exact (coeff (MvPolynomial.C (algebraMap k R x))).trans ((EndpointOrthogonality.freePivotEquiv («A» := R) i).symm.commutes _)
    · change e (Polynomial.map (algebraMap k (A)) Polynomial.X) = Polynomial.aeval (R := k) (P) Polynomial.X
      rw [Polynomial.map_X,Polynomial.aeval_X,root]
  refine ⟨a ≫ q,IsPullback.of_iso_pullback ?_ (asIso a ≪≫ sq.isoPullback) ?_ ?_,?_⟩
  · exact ⟨by rw [← eq,Category.assoc,sq.w,Category.assoc]⟩
  · simpa [Category.assoc] using eq
  · simp [Category.assoc]

  · change (Spec.map _ ≫ Spec.map _) ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦
      (coeff (MvPolynomial.C x)).trans ((EndpointOrthogonality.freePivotEquiv («A» := R) i).symm.commutes x)))

/-- The affine line in the phase coordinate is Cartesian. -/
theorem vectorPhase_lineSquare (unit : IsUnit (v i)) :
    ∃ p : (V) ⟶ (W), IsPullback (T) p (π) (Spec.algebraMap k (A)) := by
  obtain ⟨p,sq,_⟩ := vectorPhase_lineOver (k := k) v c i unit
  exact ⟨p,sq⟩

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
  (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local instance (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o

/-- The actual compact integral in the pivot direction is zero with arbitrary
constructible parameter coefficients, including on a nonreduced affine base. -/
theorem vectorPhase_pivotVanishes (unit : IsUnit (v i)) (sum : ∑ z : k, ψ z = 0) (order : IsUnit (Fintype.card k : Λ))
    (j : CompactificationOf (Over.mk (π))) :
    ∃ (p : (V) ⟶ (W)) (sq : IsPullback (T) p (π) (Spec.algebraMap k (A))),
      ∀ G : EtaleModules.{0,0} Λ (W), IsConstructibleEtaleModule Λ G →
        IsZero ((derivedLowerShriek.{0,0} p (j.baseChange sq) Λ).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj ((etaleModuleInverseImage.{0,0} Λ p).obj G ⊗
            (etaleModuleInverseImage.{0,0} Λ (T)).obj (L)))) := by
  obtain ⟨p,sq⟩ := vectorPhase_lineSquare (k := k) v c i unit
  exact ⟨p,sq,fun G h ↦ isZero_derivedLowerShriek_inverseImage_tensor_affineLineArtinSchreierSheaf
    k Λ ψ B o sum order j (Spec.algebraMap k (A)) sq G (finite_globalSections_inverseImage_of_isConstructible Λ h)⟩

end DimensionGrowth.Fourier
