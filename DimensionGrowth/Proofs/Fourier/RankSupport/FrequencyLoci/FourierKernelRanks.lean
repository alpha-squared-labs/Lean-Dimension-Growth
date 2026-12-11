/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceComparison
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierDiagonalTower
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorOrthogonality
import all DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierOpenCoefficientTower
import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankInputs

/-! All geometric ranks of the linear Fourier convolution phase in the
shared realization on arbitrary affine space. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Opposite Module
namespace DimensionGrowth.Fourier
open EndpointOrthogonality EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
  ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable {k : Type} [Field k] [Fintype k] {m : ℕ}
local notation "Ω" => Alg k
local notation "Λ" => Integral k

/-- A nonconstant affine-linear phase has zero compact rank in every degree. -/
theorem geometricRanks_vectorPhase (base : EtaleData) (odd : ringChar k ≠ 2)
    (w : Fin m → Ω) (c : Ω) (ne : w ≠ 0) (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    (base.withGeometricRanks ι).rank (geometricPolynomialPhase Set.univ
      ((∑ j : Fin m, X j * MvPolynomial.C (w j)) + MvPolynomial.C c)) ψ 0 d = 0 := by
  let V := polynomialSpaceCompactification Ω m
  rw [geometricRanks_onAffineSpace base odd _ V]
  have := ModuleCat.isZero_iff_subsingleton.mp (vectorPhase_geometricOffZero w c ne odd V d ι ψ nt)
  exact finrank_zero_of_subsingleton

/-- The constant phase has precisely one geometric compact class in degree
2m for any prescribed additive character and no classes in other degrees. -/
theorem geometricRanks_constantPhase (base : EtaleData) (odd : ringChar k ≠ 2)
    (c : Ω) (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    (base.withGeometricRanks ι).rank (geometricPolynomialPhase Set.univ (MvPolynomial.C c : Poly Ω m)) ψ 0 d =
      if d = 2*m then 1 else 0 := by
  have : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  have lf : LocallyOfFiniteType (Spec.algebraMap Ω Ω) := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Ω Ω)))
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ω Ω))
  let V := freeSpaceLineModel Ω Ω m
  let T := fourierIntegralLevelDiagram (k := k) (MvPolynomial.C c : Poly Ω m)
  let U := fourierIntegralLevelDiagram (k := k) c
  let Φ := (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber (A := ModuleCat.{0} (Λ))
  let J (i : ℕ) := chartCompactHigherImage V (Λ) i
  let χ := ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)
  let e (i : ℕ) := Functor.isoWhiskerLeft T (compactModulePoint V (Λ) i)
  rw [geometricRanks_onAffineSpace base odd _ V]
  by_cases h : d = 2*m
  · subst d
    rw [ite_eq_left rfl]
    let D := U ⋙ Φ
    let line : ModuleCat.of (Λ) (Λ) ≅ limit D := regularTowerLimit k D (fun a ↦ by
      have := phaseLevel_successor_epi (k := k) c a
      exact inferInstanceAs (Epi (Φ.map (U.map (homOfLE a.le_succ).op)))) (fun a ↦
      ⟨(regularAtPoint (k := k) c (𝟙 (Spec (.of Ω))) a).symm⟩)
    let tower := e (2*m) ≪≫ (Functor.associator T (J (2*m)) Φ).symm ≪≫
      Functor.isoWhiskerRight (diagonalIntegral_top (k := k) Ω m c) Φ
    let rankOne := χ.mapIso (lim.mapIso tower ≪≫ line.symm) ≪≫ FixedSquareEllipticOpen.extendRegularIso (specialize k ι ψ)
    exact rankOne.toLinearEquiv.finrank_eq.trans (Module.finrank_self Coeff)
  · rw [ite_eq_right h]
    have zero : IsZero (limit (T ⋙ J d ⋙ Φ)) := by
      apply isZero_limit_of_forall_isZero
      exact fun a ↦ Φ.map_isZero ((Functor.isZero_iff _).mp (diagonalIntegral_off (k := k) Ω m c d h) a)
    have vanish : IsZero (χ.obj (limit (T ⋙ fourierCompactModuleFunctor V.j (Λ) d))) := χ.map_isZero (zero.of_iso (lim.mapIso (e d)))
    let : Subsingleton ↑(χ.obj (limit (T ⋙ fourierCompactModuleFunctor V.j (Λ) d))) := ModuleCat.isZero_iff_subsingleton.mp vanish
    change finrank Coeff (χ.obj (limit (T ⋙ fourierCompactModuleFunctor V.j (Λ) d))) = 0
    exact finrank_zero_of_subsingleton

end DimensionGrowth.Fourier
