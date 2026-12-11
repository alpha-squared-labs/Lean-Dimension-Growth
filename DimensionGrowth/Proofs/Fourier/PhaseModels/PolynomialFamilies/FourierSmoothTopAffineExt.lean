/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopDenseExcision
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopDimension
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtIntegralModel

/-! The top compact Ext on a smooth irreducible variety reduces on each
given integral compactification to one connected finite étale cover of a
principal open of affine space. The chart and its compactification serve
simultaneously for every finite coefficient modulus. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Use the same proper ambient scheme as compactification of an open
subscheme, with a prescribed factorization of its structure morphism. -/
@[reducible] def fourierCompactification_openInterior {S W Z : Scheme.{0}} {p : Z ⟶ S}
    (M : CompactificationOf (Over.mk p)) (u : W ⟶ Z) [IsOpenImmersion u]
    (q : W ⟶ S) (base : q = u ≫ p) : CompactificationOf (Over.mk q) :=
  let h : Over.mk q ⟶ Over.mk M.toBase := Over.homMk (u ≫ M.immersion) (by
    change (u ≫ M.immersion) ≫ M.toBase = q
    rw [Category.assoc,show M.immersion ≫ M.toBase = p from M.obj.hom.w]
    exact base.symm)
  ⟨StructuredArrow.mk h,inferInstanceAs (IsOpenImmersion (u ≫ M.immersion)),inferInstanceAs (IsProper M.toBase)⟩

/-- On an integral proper model, one dense integral affine chart computes
the compact top group at every precision. Its map to a standard principal
open and its compactification are independent of the coefficient modulus. -/
theorem fourierSmoothTop_exists_finiteEtaleModel {K : Type} [Field K] [IsAlgClosed K]
    {Z : Scheme.{0}} (p : Z ⟶ Spec (.of K)) (e : ℕ) [SmoothOfRelativeDimension (e+1) p]
    [NoetherianSpace Z] [IrreducibleSpace Z] (M : CompactificationOf (Over.mk p))
    [IsIntegral M.space] (dense : DenseRange M.immersion) (bound : FourierFiniteTypeDimensionBound K e) :
    ∃ (W : Scheme.{0}) (_ : IsIntegral W) (_ : IsAffine W)
      (g : MvPolynomial (Fin (e+1)) K) (_ : g ≠ 0) (π : W ⟶ Spec (.of (Localization.Away g)))
      (_ : IsFinite π) (_ : Etale π) (u : W ⟶ Z) (_ : IsOpenImmersion u),
      π ≫ Spec.algebraMap K (Localization.Away g) = u ≫ p ∧ DenseRange u ∧ DenseRange (u ≫ M.immersion) ∧
      ∀ N : ℕ, 0 < N → Nonempty (fourierStacksConstantCompactExt M.immersion (ZMod N) (2*(e+1)) ≃+
        fourierStacksConstantCompactExt (u ≫ M.immersion) (ZMod N) (2*(e+1))) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth (e+1) p
  have : IsReduced Z := p.isReduced_of_smooth
  have : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
  have dim := fourierSmoothIntegral_dimension p (e+1)
  obtain ⟨W,iW,aW,u,ou,du,g,nz,π,fin,et,base⟩ := fourierIntegral_finiteEtaleAffineChart p (e+1) dim
  refine ⟨W,iW,aW,g,nz,π,fin,et,u,ou,base,du,dense.comp du M.immersion.continuous,fun N pos ↦ ?_⟩
  exact ⟨fourierStacksExt_denseOpenTop u M.immersion M.toBase e dim.le bound N pos⟩

/-- To apply the top-degree counting theorem in relative dimension `d`,
it suffices to compute the cyclic group on integral dense compactifications
of connected finite étale covers of standard affine principal opens. -/
def FourierFiniteEtaleAffineTopDegree (K : Type) [Field K] (d : ℕ) : Prop :=
  ∀ (W : Scheme.{0}) [IsIntegral W] [IsAffine W] (g : MvPolynomial (Fin d) K), g ≠ 0 →
    ∀ (π : W ⟶ Spec (.of (Localization.Away g))) [IsFinite π] [Etale π]
      (M : CompactificationOf (Over.mk (π ≫ Spec.algebraMap K (Localization.Away g)))),
      IsIntegral M.space → DenseRange M.immersion → ∀ n : ℕ,
        Nonempty (fourierStacksConstantCompactExt M.immersion (ZMod (2^n)) (2*d) ≃+ ZMod (2^n))

theorem fourierStacksExtTopDegree_of_finiteEtaleAffine {K : Type} [Field K] [IsAlgClosed K] (e : ℕ)
    (bound : FourierFiniteTypeDimensionBound K e) (degree : FourierFiniteEtaleAffineTopDegree K (e+1)) :
    FourierStacksExtTopDegree K (e+1) := by
  apply (fourierStacksExtTopDegree_iff_integralModel K (e+1)).mpr
  intro Z p _ _ _ M integral dense n
  obtain ⟨W,iW,aW,g,nz,π,fin,et,u,ou,base,du,dj,compare⟩ :=
    fourierSmoothTop_exists_finiteEtaleModel p e M dense bound
  let q := π ≫ Spec.algebraMap K (Localization.Away g)
  let L := fourierCompactification_openInterior M u q base
  exact (degree W g nz π L integral dj n).map fun ev ↦ ((compare (2^n) (by positivity)).some).trans ev

end DimensionGrowth
