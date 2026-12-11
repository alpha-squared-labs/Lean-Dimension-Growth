/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSpatialMultiplierPullback

/-! The upper compact rows of a singular ternary cubic on the original
ratio chart, before passing to any finite extension of the ground field. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier MvPolynomial
namespace DimensionGrowth.CubicRatio
open BettiPhaseGraph EllipticArtinSchreier RatioLeray RatioChart KummerSign Deligne
  ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 4000
attribute [local instance] HasDerivedCategory.standard

variable {k : Type} [Field k] [Fintype k] (P : Poly k 3) (hom : P.IsHomogeneous 3)
  (U : k) (unit : U ≠ 0) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
local notation "K" => Alg k
local notation "u" => algebraMap k (K) U
local notation "hu" => (map_ne_zero (algebraMap k (K))).mpr unit
local notation "B" => ratioTorusSource (u) true
local notation "R" => Poly (B) 2
local notation "T" => Polynomial (R)
local notation "D" => spatialRatioDenominator (K) 3
local notation "O" => Localization.Away (D)
local notation "lam" => ((lambda (u) true):(B))
local notation "r" => rho (u) true
local notation "lift" P:arg => MvPolynomial.map (algebraMap (K) (B)) P
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom φ)

include hom unit nt odd in
/-- In a singular frame the original reference rank vanishes above six,
and also in degree six whenever the last frequency is nonzero. -/
theorem singularTernary_framedRankCutoff
    (E : Vec (K) 3 ≃ₗ[(K)] Vec (K) 3) (Q H : Poly (K) 2)
    (qh : Q.IsHomogeneous 2) (qne : Q ≠ 0)
    (form : linearPullback E.toLinearMap (geometric P) = innerProjectionForm Q H)
    (w : Vec (K) 4) (d : ℕ) (high : 6 < d ∨ 6 ≤ d ∧ w (Fin.last 3) ≠ 0) :
    referenceEtale.rank (ratioPhase P U) ψ w d = 0 := by
  let := Localization.Away.isDomain (spatialRatioDenominator_ne_zero (k:=k) (m:=3))
  have two : IsUnit (2:K) := (Deligne.geometricTwo_neZero odd).out.isUnit
  let : NeZero (2:K) := ⟨two.ne_zero⟩
  let : Algebra k (R) := ((algebraMap (K) (R)).comp (algebraMap k (K))).toAlgebra
  let : IsScalarTower k (K) (R) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨h,j,f,sq,phase⟩ := spatialRatio_multiplierCover U unit P hom E Q H form
  let e := sp f.toRingHom
  let src := Spec.algebraMap (K) (O)
  let raw := chartFraction (D) (spatialRatioNumerator P U w)
  obtain ⟨J,et,ranks⟩ := spatialRatio_compactRanks P hom.totalDegree_le U w odd ψ
  rw [ranks]
  apply spatialRatio_rankZero_of_twice geometricCoefficientEmbedding ψ raw J et two odd d
  let v := quotientFourierFrequency E.toLinearMap (fun i : Fin 3 ↦ w i.castSucc)
  let s := v 0
  let H' := H+linForm (Fin.tail v)
  let κ := w (Fin.last 3)
  let A := CommAlgCat.of k (R)
  let a : Fin 1 → (R) := fun _ ↦ C (lam) * lift (Q+C s)
  let b : R := C (lam) * lift H' - C (algebraMap (K) (B) κ * (r))
  let p := multiplierSpec (multiplierGround A 1)
  let g := multiplierSpec (V:=CommAlgCat.of k (K)) (W:=A) (IsScalarTower.toAlgHom k (K) (R))
  let i := multiplierSpec (multiplierZeroMap 1 A a)
  have read : f raw = multiplierLinearPhase («S»:=A) 1 a b := phase w
  have eq : e ≫ src = p ≫ g := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [←Spec.map_comp,←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ f.commutes x))
  have ft : Algebra.FiniteType (K) (B) := by
    have : Algebra.FiniteType (K) (RatioChart.Chart (denom (u) true)) :=
      Algebra.FiniteType.trans («S»:=Polynomial (K)) inferInstance inferInstance
    exact Algebra.FiniteType.of_surjective (conicEquiv (u) (hu)).symm.toAlgHom (conicEquiv (u) (hu)).symm.surjective
  have ftR : Algebra.FiniteType (K) (R) := Algebra.FiniteType.trans («S»:=(B)) inferInstance inferInstance
  have : LocallyOfFiniteType g := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr ftR)
  have : LocallyOfFiniteType p := multiplierGroundSpec_finiteType 1 A
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ (multiplierZeroMap_surjective 1 A a)
  have : IsSeparated g := inferInstanceAs (IsSeparated (Spec.algebraMap (K) (R)))
  have : LocallyOfFiniteType i := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.FiniteType.of_surjective _ (multiplierZeroMap_surjective 1 A a))
  have : LocallyOfFiniteType (i ≫ g) := locallyOfFiniteType_comp i g
  have : IsSeparated (i ≫ g) := inferInstance
  have : QuasiCompact (i ≫ g) := quasiCompact_of_compactSpace _
  let Jz : CompactificationOf (Over.mk (i ≫ g)) := Nonempty.some IsCofiltered.nonempty
  have ftO : Algebra.FiniteType (K) (O) := Algebra.FiniteType.trans («S»:=Poly (K) 4) inferInstance inferInstance
  have : LocallyOfFiniteType src := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr ftO)
  have : QuasiCompact src := quasiCompact_of_compactSpace _
  have : LocallyOfFiniteType (e ≫ src) := eq ▸ inferInstance
  have : IsSeparated (e ≫ src) := eq ▸ inferInstance
  have : QuasiCompact (e ≫ src) := eq ▸ inferInstance
  let Jx : CompactificationOf (Over.mk (e ≫ src)) := Nonempty.some IsCofiltered.nonempty
  let site := BigEtaleSite.ofSet ({Spec (CommRingCat.of (Polynomial k))} : Set Scheme.{0})
  obtain ⟨origin⟩ := nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  let line : CompactificationOf (Over.mk (affineLineStructureMap k)) := Nonempty.some IsCofiltered.nonempty
  intro n
  let Λ := characterOrderLevel geometricCoefficientEmbedding ψ n
  let χ := orderTraceCharacterLevel geometricCoefficientEmbedding ψ k n
  have zero : ∀ J' : CompactificationOf (Over.mk (e ≫ src)),
      IsZero ((multiplierCompactDegree Λ (e ≫ src) J' (d:ℤ)).obj (projectMultiplierPhase χ (f raw))) := by
    rw [eq,read]
    intro J'
    rcases high with far | ⟨near,nk⟩
    · exact singularConic_multiplierAbove (u) (hu) Q H' s κ geometricCoefficientEmbedding ψ odd nt n
        site origin line qh qne d far J' Jz
    · exact singularConic_multiplierFromSix (u) (hu) Q H' s κ geometricCoefficientEmbedding ψ odd nt n
        site origin line nk qh qne d near J' Jz
  obtain ⟨changePhase⟩ := spatialRatio_characterPullback χ site origin (f.restrictScalars k) raw
  apply singularConic_coverCompactTransfer (u) (hu) two.ne_zero src (EndpointOrthogonality.stacksCompactification J) e sq
    Jx (projectMultiplierPhase χ raw) (d:ℤ)
  exact (zero Jx).of_iso ((multiplierCompactDegree Λ (e ≫ src) Jx (d:ℤ)).mapIso changePhase)

end DimensionGrowth.CubicRatio
