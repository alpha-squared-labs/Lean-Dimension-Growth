/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierNonclosedLocalAlgebra
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalSchemeComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.SpecializationMorphism
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.EtaleLocalRingBaseChange

/-! Coefficient fields of the geometric strict local rings on the parameter plane. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

section Coordinates
variable (k : Type) [Field k] [NeZero (2 : k)] (d : ℕ)
local notation "A" => MvPolynomial (Fin d) k
local notation "S" => Spec (.of (A))
variable (B : BigEtaleSite.{0}) (inc : B.Contains (Spec (.of (MvPolynomial (Fin d) k))))
    (s : GeometricPoint (Spec (.of (MvPolynomial (Fin d) k))))
local notation "y" => s.hom (closedPoint s.residueField)
local notation "O" => ↥(etaleLocalRing B (S) inc s)

/-- Independent coordinates at a point of affine d-space give a separably closed
coefficient field in the strict local ring. Adjoining the line coordinate
increases the remaining transcendence degree by at most one. -/
theorem fourierAffineCoordinates_strictPolynomialField (b t : ℕ) (total : d = b+t)
    (tr : ↑t ≤ Algebra.trdeg k ((A) ⧸ (y).asIdeal)) :
    ∃ (L : Type) (_ : Field L) (_ : IsSepClosed L) (_ : NeZero (2 : L)) (_ : Algebra k L) (_ : Algebra L (O)),
      (algebraMap L (O)).comp (algebraMap k L) =
        (Spec.preimage (strictHenselizationToBase B (S) inc s)).hom.comp (algebraMap k (A)) ∧
      Algebra.trdeg L (Polynomial (O)) ≤ ↑(b+1 : ℕ) := by
  let P := (S).presheaf.stalk (y)
  let g := (StructureSheaf.toStalk (A) (y)).hom
  let : Algebra (A) P := g.toAlgebra
  have : IsLocalization.AtPrime P (y).asIdeal := StructureSheaf.IsLocalization.to_stalk (A) (y)
  have reg := (y).asIdeal.primeCompl_le_nonZeroDivisors
  have : IsDomain P := IsLocalization.isDomain_of_le_nonZeroDivisors (M := (y).asIdeal.primeCompl) P reg
  have : IsIntegrallyClosed P := isIntegrallyClosed_of_isLocalization _ _ reg
  obtain ⟨hdom, _⟩ := isDomain_and_isIntegrallyClosed_of_isHenselization P (O) (ResidueField (O))
  let γ := structureSheafStalkFromLocalRing B (S) inc s
  let φ := γ.comp g
  let : Algebra (A) (O) := φ.toAlgebra
  let : Algebra k (O) := (φ.comp (algebraMap k (A))).toAlgebra
  have : IsScalarTower (A) P (O) := .of_algebraMap_eq' rfl
  have : IsScalarTower k (A) (O) := .of_algebraMap_eq' rfl
  have : Module.FaithfullyFlat P (O) := IsHenselization.faithfullyFlat (L := ResidueField (O))
  have inj : Function.Injective φ := (FaithfulSMul.algebraMap_injective P (O)).comp (IsLocalization.injective P reg)
  have : FaithfulSMul (A) (O) := (faithfulSMul_iff_algebraMap_injective (A) (O)).2 inj
  have : FaithfulSMul k (A) := (faithfulSMul_iff_algebraMap_injective k (A)).2 (algebraMap k (A)).injective
  have : Algebra.IsAlgebraic (A) P := IsLocalization.isAlgebraic (R := (A)) («S» := P) (y).asIdeal.primeCompl
  have : Algebra.IsAlgebraic P (O) := isAlgebraic_of_isHenselization P (O) (ResidueField (O)) (FractionRing P)
  have : Algebra.IsAlgebraic (A) (O) := Algebra.IsAlgebraic.trans (A) P (O)
  have small : Algebra.trdeg k (O) ≤ ↑(b+t : ℕ) := by
    rw [← trdeg_add_eq («A» := (O)) k (A), @trdeg_eq_zero (A) (O) _ _ _ inferInstance, add_zero,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fin]
    simp [total]
  have map_eq : Spec.map (CommRingCat.ofHom φ) = strictHenselizationToBase B (S) inc s := by
    rw [strictHenselizationToBase, Spec.fromSpecStalk_eq,← Spec.map_comp]
    rfl
  have centre : (maximalIdeal (O)).comap φ = (y).asIdeal := by
    exact congrArg PrimeSpectrum.asIdeal ((congrArg (fun h : Spec (.of (O)) ⟶ (S) ↦ h (closedPoint (O))) map_eq).trans
      (strictHenselizationToBase_closedPoint B (S) inc s))
  let u : (A) →ₐ[k] (O) := IsScalarTower.toAlgHom k (A) (O)
  have large := tr.trans (fourierPoint_residueTranscendence u (y) centre)
  obtain ⟨L,fld,sep,alg,w,dim⟩ := fourierPoint_polynomialCoefficientField k (O) b t large small
  have two : NeZero (2 : L) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k L)).mpr (NeZero.ne (2 : k))⟩
  refine ⟨L,fld,sep,two,alg,w.toAlgebra,?_,dim⟩
  rw [← map_eq, Spec.preimage_map]
  exact RingHom.ext (fun r ↦ w.commutes r)

end Coordinates

variable (k : Type) [Field k] [NeZero (2 : k)]
local notation "A" => MvPolynomial (Fin 2) k
local notation "S" => Spec (.of (A))
variable (B : BigEtaleSite.{0}) (inc : B.Contains (Spec (.of (MvPolynomial (Fin 2) k))))
    (s : GeometricPoint (Spec (.of (MvPolynomial (Fin 2) k))))
local notation "y" => s.hom (closedPoint s.residueField)
local notation "O" => ↥(etaleLocalRing B (S) inc s)

/-- At every nonclosed point of the parameter plane the polynomial line
over the strict local ring is an algebra of transcendence degree at most
two over a separably closed field of characteristic different from two. -/
theorem fourierPlane_strictPolynomialField (nc : ¬ IsClosed ({(y)} : Set (S))) :
    ∃ (L : Type) (_ : Field L) (_ : IsSepClosed L) (_ : NeZero (2 : L)) (_ : Algebra k L) (_ : Algebra L (O)),
      (algebraMap L (O)).comp (algebraMap k L) =
        (Spec.preimage (strictHenselizationToBase B (S) inc s)).hom.comp (algebraMap k (A)) ∧
      Algebra.trdeg L (Polynomial (O)) ≤ 2 :=
  fourierAffineCoordinates_strictPolynomialField k 2 B inc s 1 1 rfl (fourierNonclosed_quotientTranscendence _ nc)

end DimensionGrowth
