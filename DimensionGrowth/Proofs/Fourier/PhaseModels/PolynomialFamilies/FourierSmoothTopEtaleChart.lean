/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtCurveChart
public import StacksFrontier.RingTheory.Etale.FiniteEtaleAffineSpace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension

/-! Separable parameters in arbitrary dimension, on a dense affine open of
the given integral finite-type scheme. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every integral finite-type scheme of dimension `d` over a perfect field
contains a dense integral affine open finite étale over a principal open of
affine `d`-space. Both maps to the given field are identified. -/
theorem fourierIntegral_finiteEtaleAffineChart {K : Type} [Field K] [PerfectField K]
    {Z : Scheme.{0}} [IsIntegral Z] [CompactSpace Z] (p : Z ⟶ Spec (.of K))
    [LocallyOfFiniteType p] (d : ℕ) (dim : topologicalKrullDim Z = d) :
    ∃ (W : Scheme.{0}) (_ : IsIntegral W) (_ : IsAffine W)
      (i : W ⟶ Z) (_ : IsOpenImmersion i), DenseRange i ∧
      ∃ (g : MvPolynomial (Fin d) K) (_ : g ≠ 0) (π : W ⟶ Spec (.of (Localization.Away g))),
        IsFinite π ∧ Etale π ∧ π ≫ Spec.algebraMap K (Localization.Away g) = i ≫ p := by
  obtain ⟨R,u,hu,pt,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show genericPoint Z ∈ (⊤ : Z.Opens) from trivial)
  have : Nonempty (Spec R) := ⟨pt.choose⟩
  have : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion u
  have : IsDomain R := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  let q := u ≫ p
  let : Algebra K R := (Spec.preimage q).hom.toAlgebra
  have fac : Spec.algebraMap K R = q := Spec.map_preimage q
  have ft : LocallyOfFiniteType (Spec.map (Spec.preimage q)) := by
    rw [Spec.map_preimage]
    exact inferInstanceAs (LocallyOfFiniteType (u ≫ p))
  have : Algebra.FiniteType K R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft)
  have dense : DenseRange u := u.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have dR : ringKrullDim R = d := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).symm.trans
    ((le_antisymm u.isOpenEmbedding.isInducing.topologicalKrullDim_le
      (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K p u dense)).trans dim)
  obtain ⟨a,nza,g,nzg,ψ,fin,et,hbase⟩ := Stacks.GenericFiniteEtale.exists_finite_etale_away_mvPolynomial K R d dR
  have : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nza)
  let W := Spec (.of (Localization.Away a))
  let v := Spec.algebraMap R (Localization.Away a)
  let π := Spec.map (CommRingCat.ofHom ψ)
  have : IsOpenImmersion (v ≫ u) := inferInstanceAs (IsOpenImmersion (Spec.algebraMap R (Localization.Away a) ≫ u))
  refine ⟨W,inferInstanceAs (IsIntegral (Spec _)),inferInstanceAs (IsAffine (Spec _)),v ≫ u,inferInstance,
    (v ≫ u).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _),g,nzg,π,
    (IsFinite.SpecMap_iff _).2 fin,(HasRingHomProperty.Spec_iff (P := @Etale)).2 et,?_⟩
  rw [Category.assoc]
  change π ≫ _ = v ≫ q
  rw [← fac]
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact (hbase x).trans (IsScalarTower.algebraMap_apply K R (Localization.Away a) x)

end DimensionGrowth
