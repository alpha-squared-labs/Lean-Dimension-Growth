/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitFreeSpaceSpecialization
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChosenCompactification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.LowerShriekUnconditional

/-! Linear phase orthogonality on affine m-space for the original integral
character tower, including nonconstant coefficients over an affine base. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Fourier
open EndpointOrthogonality EllipticArtinSchreier EtaleCompactSections EtaleLinearHom EtaleBaseChange
  ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable {R : Type} [CommRing R] {m : ℕ}
    (w : Fin m → R) (c : R) (i : Fin m)
local notation "P" => (∑ j : Fin m, MvPolynomial.X j * MvPolynomial.C (w j)) + MvPolynomial.C c
local notation "I" => {j : Fin m // j ≠ i}
local notation "A" => MvPolynomial (I) R

/-- A unit coefficient allows the original linear phase, including its
constant, to serve as an affine coordinate over all remaining variables. -/
theorem vectorPhase_coordinate (unit : IsUnit (w i)) :
    ∃ e : Polynomial (A) ≃+* Poly R m,
      (∀ v : A, e (Polynomial.C v) = (freePivotEquiv («A» := R) i).symm (Polynomial.C v)) ∧
        e Polynomial.X = (P) := by
  let u := Units.map (MvPolynomial.C : R →+* (A)).toMonoidHom unit.unit
  let d : A := (∑ j : I, MvPolynomial.X j * MvPolynomial.C (w j)) + MvPolynomial.C c
  let peel := freePivotEquiv («A» := R) i
  let sh := endpointAffineParameter u d
  refine ⟨sh.toRingEquiv.trans peel.symm.toRingEquiv,fun v ↦ congrArg peel.symm (sh.commutes v),?_⟩
  apply peel.injective
  change peel (peel.symm (sh Polynomial.X)) = peel (P)
  rw [peel.apply_symm_apply, endpointAffineParameter_X,freePivotEquiv_linear]
  rfl

variable {k : Type} [Field k] [Fintype k] [Nontrivial R] [Algebra k R]
local notation "p" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* Poly R m))
local notation "u" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* (A)))

/-- On every affine base on which a slope is invertible, a single relative
compactification of affine space fixes the original regular character in all
cohomological degrees and at every binary level. -/
theorem vectorPhase_fixed (odd : ringChar k ≠ 2) (unit : IsUnit (w i)) :
    ∃ V : TauCeti.Compactification (p), RegularPhaseFixed (k := k) (P) V := by
  classical
  obtain ⟨e,coeff,gen⟩ := vectorPhase_coordinate w c i unit
  let a : CommRingCat.of (Polynomial (A)) ⟶ CommRingCat.of (Poly R m) := CommRingCat.ofHom e.toRingHom
  let θ := Spec.map a
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso θ := inferInstanceAs (IsIso (Spec.map a))
  have baseEq : θ ≫ standardCompactLineProjection (A) ≫ (u) = (p) := by
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦
      (coeff (MvPolynomial.C x)).trans ((freePivotEquiv («A» := R) i).symm.commutes x)))
  let C := polynomialIndexCompactification R (I)
  let s := Spec.algebraMap k R
  have base : (u) ≫ s = Spec.algebraMap k (A) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k R (A)).symm)
  let V := compactLineOverModel k (A) s C base
  refine ⟨V.precomp θ baseEq,?_⟩
  intro n d z
  let L := Level k n
  let ψ := universal k (ZMod (2^n))
  let F := characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial (A)) Polynomial.X).1 ψ
  let G := characterSheaf (P) (finiteEtale_fibre k (Poly R m) (P)).1 ψ
  let α : (arithmeticPullback θ (ModuleCat.{0} L)).obj F ≅ G :=
    characterPullback ψ e.toRingHom (fun x ↦ (coeff (MvPolynomial.C (algebraMap k R x))).trans
      ((freePivotEquiv («A» := R) i).symm.commutes (algebraMap k R x))) _ _ gen
  let iso := compactInteriorIso V θ baseEq L F ≪≫ (extensionByZero (V.precomp θ baseEq).j L).mapIso α
  exact fixedScalarUnderIso (((push V.p L).rightDerived d).mapIso iso) (ψ z)
    (regularUnitOverModel_scalar s C base odd n z d)

/-- The whole compact tower over a unit-slope chart specializes to zero
at every nontrivial complex additive character, in every degree. -/
theorem vectorPhase_specializes (odd : ringChar k ≠ 2) (unit : IsUnit (w i)) :
    ∃ V : TauCeti.Compactification (p), RegularPhaseSpecializes (k := k) (P) V := by
  obtain ⟨V,hV⟩ := vectorPhase_fixed w c i odd unit
  exact ⟨V,RegularPhaseFixed.specializes (P) V hV⟩

/-- On geometric affine space every nonzero frequency has zero compact
cohomology after the integral limit, on any specified compactification. -/
theorem vectorPhase_geometricOffZero {K : Type} [Field K] [IsAlgClosed K] [Algebra k K]
    (v : Fin m → K) (d : K) (ne : v ≠ 0) (odd : ringChar k ≠ 2)
    (C : TauCeti.Compactification (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* Poly K m))))
    (a : ℕ) (ι : Coeff →+* ℂ) (χ : AddChar k ℂ) (nt : χ ≠ 1) :
    IsZero (phaseModelModule ((∑ j : Fin m, MvPolynomial.X j * MvPolynomial.C (v j)) + MvPolynomial.C d) C a ι χ) := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! h; exact ne (funext h)
  obtain ⟨V,hV⟩ := vectorPhase_fixed v d i odd hi.isUnit
  exact phaseModelModule_zero_of_baseChange _ C V
    (fun {_ _} q _ ↦ Stacks.EtaleCohomology.cohomologyCommutesWithBaseChange_of_isProper q) hV a ι χ nt

/-- Away from the antidiagonal, the sum of the two Fourier kernel phases has
zero specialized compact cohomology in every degree on every compactification. -/
theorem vectorKernel_offAntidiagonal {K : Type} [Field K] [IsAlgClosed K] [Algebra k K]
    (x y : Fin m → K) (off : x ≠ -y) (odd : ringChar k ≠ 2)
    (C : TauCeti.Compactification (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* Poly K m))))
    (a : ℕ) (ι : Coeff →+* ℂ) (χ : AddChar k ℂ) (nt : χ ≠ 1) :
    IsZero (phaseModelModule
      ((∑ j : Fin m, MvPolynomial.X j * MvPolynomial.C (x j)) +
       (∑ j : Fin m, MvPolynomial.X j * MvPolynomial.C (y j))) C a ι χ) := by
  have ne : x+y ≠ 0 := fun h ↦ off (eq_neg_of_add_eq_zero_left h)
  simpa only [Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib,map_zero,add_zero] using
    vectorPhase_geometricOffZero (x+y) 0 ne odd C a ι χ nt

end DimensionGrowth.Fourier
