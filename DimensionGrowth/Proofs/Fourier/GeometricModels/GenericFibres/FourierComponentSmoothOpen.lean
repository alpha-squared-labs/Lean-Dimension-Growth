/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierComponentJacobianCut
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import StacksFrontier.RingTheory.Smooth.LocallyStandardSmoothDimension

/-! A bounded smooth principal open of an original parameter component. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On a prime component of the expected dimension, the ambient Jacobian
minor defines a smooth principal open on the component itself. -/
theorem component_smoothAtJacobianMinor {k : Type} [Field k] {n s : ℕ}
    (P : Ideal (Poly k n)) [P.IsPrime] (g : Fin s → Poly k n) (c : Fin s ↪ Fin n)
    (vanish : ∀ i, g i ∈ P) (live : Marmon.jacobianMinor g c ∉ P)
    (a : Fin (n-s) → Fin n)
    (ind : AlgebraicIndependent k (fun i ↦ Ideal.Quotient.mkₐ k P (X (a i)))) :
    Algebra.Smooth k (Localization.Away (Ideal.Quotient.mk P (Marmon.jacobianMinor g c))) := by
  let I := Ideal.span (Set.range g)
  let h := Marmon.jacobianMinor g c
  let hI := Ideal.Quotient.mk I h
  let A := Poly k n ⧸ P
  let R := Localization.Away hI
  let B := Localization.Away (Ideal.Quotient.mk P h)
  have sub : I ≤ P := Ideal.span_le.mpr (Set.range_subset_iff.mpr vanish)
  let φ := Ideal.Quotient.factorₐ k sub
  let : IsLocalization.Away (φ hI) B := by
    change IsLocalization.Away (Ideal.Quotient.factorₐ k sub (Ideal.Quotient.mk I h)) B
    rw [Ideal.Quotient.factorₐ_apply_mk]
    infer_instance
  let f : R →ₐ[k] B := IsLocalization.Away.mapₐ R B φ hI
  have surj : Function.Surjective f := IsLocalization.Away.mapₐ_surjective_of_surjective hI
    (f := φ) (Ideal.Quotient.factor_surjective sub)
  have nz : Ideal.Quotient.mk P h ≠ 0 := fun eq ↦ live (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  let : IsDomain B := Localization.Away.isDomain nz
  let : Nontrivial R := f.toRingHom.domain_nontrivial
  have std := Marmon.jacobianMinor_standardSmooth g c
  let : Algebra.Smooth k R := RingHom.smooth_algebraMap.mp
    ((RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth _ _ std).smooth)
  have dim : ringKrullDim R = ((n-s : ℕ) : WithBot ℕ∞) :=
    Algebra.ringKrullDim_eq_of_locally_isStandardSmoothOfRelativeDimension
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ std)
  let : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have inj : Function.Injective (algebraMap A B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  exact smooth_fullDimensionalQuotient f surj dim
    (independent_coordinates_le_dimension (ind.map' (f := IsScalarTower.toAlgHom k A B) inj))

/-- The degree and characteristic thresholds precede the choice of the
algebraically closed field, the bounded parameter set, and its top component. -/
theorem uniform_topComponentSmoothOpen (b n r : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k], D < ringChar k →
      ∀ (S C : Set (Vec k n)), complexity S b → affineDim S = r → topComponent S C r →
      ∃ h : Poly k n, h ∉ vanishingIdeal k C ∧ h.totalDegree ≤ (n-r)*D ∧
        Algebra.Smooth k (Localization.Away (Ideal.Quotient.mk (vanishingIdeal k C) h)) := by
  classical
  obtain ⟨D,cut⟩ := uniform_componentJacobianCut b n r
  refine ⟨D,fun k _ _ large S C size dim top ↦ ?_⟩
  let P := vanishingIdeal k C
  let : P.IsPrime := top.2.1
  let A := Poly k n ⧸ P
  let q := Ideal.Quotient.mkₐ k P
  let F := FractionRing A
  let φ := IsScalarTower.toAlgHom k A F
  let x : Fin n → F := fun j ↦ φ (q (X j))
  have ev : aeval x = φ.comp q := by ext i; simp only [aeval_X,AlgHom.comp_apply]; rfl
  have van (t : Poly k n) : aeval x t = 0 ↔ t ∈ P := by
    rw [ev,AlgHom.comp_apply]
    exact (map_eq_zero_iff φ (IsFractionRing.injective A F)).trans Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨r',a,dimA,ind⟩ := independent_projective_coordinates P
  have eq : r' = r := by exact_mod_cast dimA.symm.trans top.2.2.1
  subst r'
  have inj : Function.Injective a := fun i j e ↦ ind.injective (by rw [e])
  let v : Fin r ↪ Fin n := ⟨a,inj⟩
  let W := (Set.range v)ᶜ
  have card : Fintype.card W = n-r := by
    change Fintype.card (↥((Set.range v)ᶜ)) = n-r
    rw [Fintype.card_compl_set,Fintype.card_range v]
    simp
  let c : Fin (n-r) ↪ Fin n := (Fintype.equivFinOfCardEq card).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ W))
  have disj (i) : c i ∉ Set.range v := ((Fintype.equivFinOfCardEq card).symm i).property
  obtain ⟨g,vanish,bound,live⟩ := cut k F large S size (dimAtMost_of_affineDim_le _ dim.le)
    x (fun t ht ↦ (van t).mpr (fun z hz ↦ top.2.2.2 hz t ht)) v (ind.map' (f := φ) (IsFractionRing.injective A F))
    (n-r) c disj
  have nr : r ≤ n := by simpa using Fintype.card_le_of_injective a inj
  have nr' : n-(n-r) = r := by omega
  have hn := (van _).not.mp live
  refine ⟨_,hn,bound,?_⟩
  apply component_smoothAtJacobianMinor P g c (fun i ↦ (van _).mp (vanish i).2) hn
    (fun i ↦ a (Fin.cast nr' i))
  exact ind.comp (Fin.cast nr') (Fin.cast_injective _)

end DimensionGrowth.Fourier
