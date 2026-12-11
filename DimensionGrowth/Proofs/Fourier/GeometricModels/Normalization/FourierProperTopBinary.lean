/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension
public import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen

/-! The remaining binary top group on a dense finite étale chart is the ordinary
top group of its integral proper compactification. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]

/-- Removing a nonempty open's complement preserves compact top-degree Ext
on any given proper model, at all binary precisions. -/
theorem fourierGeometricDenseOpenTop {U V Y : Scheme.{0}} [IrreducibleSpace V] [Nonempty U]
    (u : U ⟶ V) [IsOpenImmersion u] (j : V ⟶ Y) [IsOpenImmersion j] (p : Y ⟶ Spec (.of K))
    [IsProper p] (e : ℕ) (dim : topologicalKrullDim V ≤ (e+1 : ℕ)) (a : ℕ) :
    Nonempty (fourierStacksConstantCompactExt j (ZMod (2^a)) (2*(e+1)) ≃+
      fourierStacksConstantCompactExt (u ≫ j) (ZMod (2^a)) (2*(e+1))) := by
  obtain ⟨C,i,closed,outside,small⟩ := fourierDenseOpen_complementDimension u e dim
  let R := ZMod (2^a)
  let F := (constantSheaf V.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let q := 2*e+1
  have exc := fourierCompactModule_exciseOfAffineAnnihilator u j i p outside 2 e small
    (fourierGeometricAffineSpace_binaryBound K e) F a (coefficientAnnihilator_of_ring F (ZMod.natCast_self _))
    q (by dsimp [q]; omega)
  let res := (fourierCompactModuleFunctor (u ≫ j) R (q+1)).mapIso (arithmeticPullbackConstant
    (ModuleCat.{0} R) u (ModuleCat.of R R))
  rw [show 2*(e+1) = q+1 by dsimp [q]; omega]
  exact ⟨(fourierStacksConstantCompactExtEquiv j R _).symm.trans ((fourierStacksConstantCompactEquiv j R _).symm.trans
    ((exc ≪≫ res).toLinearEquiv.toAddEquiv.trans ((fourierStacksConstantCompactEquiv (u ≫ j) R _).trans
      (fourierStacksConstantCompactExtEquiv (u ≫ j) R _))))⟩

/-- Ordinary cohomology of the constant sheaf of binary coefficients in the indicated degree. -/
abbrev fourierOrdinaryConstantBinary (X : Scheme.{0}) (n : ℕ) :=
  Sheaf.H.{0} (underlyingAbelian ((constantSheaf X.smallEtaleTopology (ModuleCat.{0} (ZMod 2))).obj
    (ModuleCat.of (ZMod 2) (ZMod 2)))) n

/-- The top compact group of a dense open of an integral proper scheme is
the top ordinary group of the ambient scheme, even when the boundary is singular. -/
theorem fourierCompactTop_eq_properOrdinary {U X : Scheme.{0}} [IrreducibleSpace X] [Nonempty U]
    (j : U ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K)) [IsProper p]
    (e : ℕ) (dim : topologicalKrullDim X ≤ (e+1 : ℕ)) :
    Nonempty (fourierStacksConstantCompactExt j (ZMod 2) (2*(e+1)) ≃+
      fourierOrdinaryConstantBinary X (2*(e+1))) := by
  obtain ⟨v⟩ := fourierGeometricDenseOpenTop j (𝟙 X) p e dim 1
  have same (f g : U ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g] (eq : f = g) :
      fourierStacksConstantCompactExt f (ZMod 2) (2*(e+1)) ≃+ fourierStacksConstantCompactExt g (ZMod 2) (2*(e+1)) := by
    subst g
    exact AddEquiv.refl _
  let w := same j (j ≫ 𝟙 X) (Category.comp_id j).symm
  let N : CompactificationOf (Over.mk p) := ⟨StructuredArrow.mk (𝟙 (Over.mk p)),inferInstanceAs (IsOpenImmersion (𝟙 X)),inferInstanceAs (IsProper p)⟩
  let F := (constantSheaf X.smallEtaleTopology (ModuleCat.{0} (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2))
  exact ⟨w.trans (v.symm.trans ((fourierStacksConstantCompactExtEquiv (𝟙 X) (ZMod 2) _).symm.trans
    ((fourierStacksConstantCompactEquiv (𝟙 X) (ZMod 2) _).symm.trans (fourierCompactCohomologyOfProper N F _))))⟩

/-- The ordinary top binary group has order at most two on every integral
proper d-dimensional scheme over the specified field. -/
def FourierProperOrdinaryBinaryTop (k : Type) [Field k] (d : ℕ) : Prop :=
  ∀ (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p], topologicalKrullDim X = d →
    Finite (fourierOrdinaryConstantBinary X (2*d)) ∧ Nat.card (fourierOrdinaryConstantBinary X (2*d)) ≤ 2

/-- In positive dimension the finite étale chart test and the ordinary test
on integral proper schemes are equivalent. -/
theorem fourierFiniteEtaleBinary_iff_properOrdinary (e : ℕ) :
    FourierFiniteEtaleAffineBinaryBound K (e+1) ↔ FourierProperOrdinaryBinaryTop K (e+1) := by
  constructor
  · intro chart X _ p _ dim
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
    obtain ⟨W,integral,affine,j,openJ,dense,g,nz,π,finite,etale,baseEq⟩ :=
      fourierIntegral_finiteEtaleAffineChart p (e+1) dim
    let h : Over.mk (π ≫ Spec.algebraMap K (Localization.Away g)) ⟶ Over.mk p := Over.homMk j baseEq.symm
    let M : CompactificationOf (Over.mk (π ≫ Spec.algebraMap K (Localization.Away g))) :=
      ⟨StructuredArrow.mk h,openJ,inferInstanceAs (IsProper p)⟩
    obtain ⟨fin,small⟩ := chart W g nz π M (inferInstanceAs (IsIntegral X)) dense
    have : Finite (fourierStacksConstantCompactExt j (ZMod 2) (2*(e+1))) := fin
    obtain ⟨v⟩ := fourierCompactTop_eq_properOrdinary j p e dim.le
    exact ⟨Finite.of_injective v.symm v.symm.injective, (Nat.card_congr v.toEquiv.symm).trans_le small⟩
  · intro proper W _ _ g nz π _ _ M integral dense
    let A := MvPolynomial (Fin (e+1)) K
    let R := Localization.Away g
    let v := Spec.algebraMap A R
    let f := Spec.algebraMap K A
    have : IsOpenImmersion v := IsOpenImmersion.of_isLocalization g
    have : SmoothOfRelativeDimension (e+1) f := phaseProjection_polynomialSmooth K (e+1)
    have comp {Y Z : Scheme} (a : Y ⟶ Z) (b : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension 0 a]
        [SmoothOfRelativeDimension (e+1) b] : SmoothOfRelativeDimension (e+1) (a ≫ b) :=
      Nat.zero_add (e+1) ▸ (inferInstanceAs (SmoothOfRelativeDimension (0+(e+1)) (a ≫ b)))
    have : SmoothOfRelativeDimension (e+1) (v ≫ f) := comp v f
    have eq : v ≫ f = Spec.algebraMap K R := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      ext x
      exact (IsScalarTower.algebraMap_apply K A R x).symm
    have : SmoothOfRelativeDimension (e+1) (Spec.algebraMap K R) := eq ▸ this
    have := comp π (Spec.algebraMap K R)
    have dim := fourierSmoothIntegral_dimension (π ≫ Spec.algebraMap K R) (e+1)
    have dimX : topologicalKrullDim M.space = (e+1 : ℕ) :=
      (le_antisymm (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K M.toBase M.immersion dense)
        M.immersion.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans dim
    obtain ⟨fin,small⟩ := proper M.space M.toBase dimX
    obtain ⟨v⟩ := fourierCompactTop_eq_properOrdinary (U := W) M.immersion M.toBase e dimX.le
    exact ⟨Finite.of_injective v v.injective, (Nat.card_congr v.toEquiv).trans_le small⟩

/-- Finite birational morphisms between integral proper schemes preserve the
ordinary top group. Both groups are computed on the same dense open. -/
theorem fourierFiniteBirational_top {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of K)) [IsProper p] (f : Y ⟶ X) [IsFinite f] (bir : IsBirational f)
    (e : ℕ) (dim : topologicalKrullDim X ≤ (e+1 : ℕ)) :
    Nonempty (fourierOrdinaryConstantBinary X (2*(e+1)) ≃+
      fourierOrdinaryConstantBinary Y (2*(e+1))) := by
  have : Finite (irreducibleComponents X) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have : Finite (irreducibleComponents Y) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨U,dense,iso⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational f bir
    (Or.inl inferInstance) (Or.inl ⟨inferInstance,inferInstance⟩)
  have : Nonempty U := dense.nonempty.to_subtype
  let u := f ∣_ U
  let i := inv u ≫ (f ⁻¹ᵁ U).ι
  have sq : IsPullback (𝟙 U.toScheme) i U.ι f := by
    apply (isPullback_morphismRestrict f U).of_iso (asIso u) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    all_goals simp [u,i]
  let R := ZMod 2
  let F := (constantSheaf U.toScheme.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let n := 2*(e+1)
  let cmp (Z : Scheme.{0}) (j : U.toScheme ⟶ Z) [IsOpenImmersion j] :=
    (fourierStacksConstantCompactEquiv j R n).trans (fourierStacksConstantCompactExtEquiv j R n)
  obtain ⟨left⟩ := fourierCompactTop_eq_properOrdinary U.ι p e dim
  obtain ⟨right⟩ := fourierCompactTop_eq_properOrdinary i (f ≫ p) e ((quasiFinite_dimension_le f).trans dim)
  exact ⟨left.symm.trans ((cmp X U.ι).symm.trans ((sharedOpen_compactCohomology i U.ι f sq F n).trans
    ((cmp Y i).trans right)))⟩

/-- For the remaining compact test it suffices to compute ordinary top
cohomology on integral normal proper schemes. -/
def FourierNormalProperOrdinaryBinaryTop (k : Type) [Field k] (d : ℕ) : Prop :=
  ∀ (X : Scheme.{0}) [IsIntegral X] [IsNormal X] (p : X ⟶ Spec (.of k)) [IsProper p],
    topologicalKrullDim X = d →
    Finite (fourierOrdinaryConstantBinary X (2*d)) ∧ Nat.card (fourierOrdinaryConstantBinary X (2*d)) ≤ 2

/-- Passing to the finite normalization suffices in every positive dimension,
without a resolution of singularities hypothesis. -/
theorem fourierProperBinary_iff_normal (e : ℕ) :
    FourierProperOrdinaryBinaryTop K (e+1) ↔ FourierNormalProperOrdinaryBinaryTop K (e+1) := by
  constructor
  · exact fun h X _ _ p _ dim ↦ h X p dim
  · intro normal X _ p _ dim
    let Y := normalizationSchemeOverField K p
    let ν := normalizationOverField K p
    let hX := finite_irreducibleComponents_of_locallyOfFiniteType K p
    have : IsIntegral Y := Scheme.isIntegral_normalizationScheme X hX
    have : IsNormal Y := Scheme.isNormal_normalizationScheme X hX
    have : IsFinite ν := isFinite_normalizationOverField K p
    have bir : IsBirational ν := Scheme.isBirational_normalization X hX
    have : IsDominant ν := isDominant_normalizationOverField K p
    have : Surjective ν := ⟨Set.range_eq_univ.mp
      (ν.isClosedMap.isClosed_range.closure_eq.symm.trans ν.denseRange.closure_range)⟩
    have eq := topologicalKrullDim_eq_of_isIntegralHom_of_surjective ν
    obtain ⟨fin,small⟩ := normal Y (ν ≫ p) (eq.trans dim)
    obtain ⟨v⟩ := fourierFiniteBirational_top p ν bir e dim.le
    exact ⟨Finite.of_injective v v.injective, (Nat.card_congr v.toEquiv).trans_le small⟩

/-- For the realization of `Claim.fourierSupport` it suffices, in addition to the given Fourier
input, to bound ordinary constant binary cohomology on normal integral proper
schemes of dimension at least two over the original geometric fields. -/
theorem geometricRanks_fourierSupport_of_normalProperTop (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierNormalProperOrdinaryBinaryTop (Alg k) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply geometricRanks_fourierSupport_of_compactTop E ι fourier
  intro k _ _ odd e
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  exact (fourierFiniteEtaleBinary_iff_properOrdinary (e+1)).mpr
    ((fourierProperBinary_iff_normal (e+1)).mpr (top k odd e))

end DimensionGrowth
