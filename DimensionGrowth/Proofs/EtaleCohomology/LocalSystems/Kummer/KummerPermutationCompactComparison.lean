/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerUnitPhaseTower
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerCoverCompactOnUnit
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerTopSupport

/-! Compact cohomology comparison for the square-root cover of the quadratic unit. The coefficient
projection is constructed on the finite étale unit chart before taking compact cohomology. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Twists
open FourierConstructibleCurve KummerSign EtaleCompactSections EtaleBaseChange EtaleLinearHom Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {p n m b c : ℕ} (T : Twists k p n m)
  (z : Vec (Alg k) p) (w : Vec (Alg k) m) (size : T.size b) (cover : T.kummerCover.size c)
  (odd : ringChar k ≠ 2) (nt : ¬ ∀ x ∈ T.domain z, eval x (T.kummerUnitPolynomial z) = 1)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "S₀" => T.domain z
local notation "Y₀" => T.kummerCover.domain z
local notation "A" => fourierComponentRing (S₀)
local notation "B" => fourierComponentRing (Y₀)
local notation "r" => Ideal.Quotient.mk (vanishingIdeal Ω (S₀)) (T.phasePolynomial z w)
local notation "u" => Ideal.Quotient.mk (vanishingIdeal Ω (S₀)) (T.kummerUnitPolynomial z)
local notation "L" => Localization.Away (u)
local notation "loc" => algebraMap (A) (L)
local notation "π₀" => Spec.algebraMap (L) (Cover ((loc) (u)))
local notation "h" => T.kummerUnitIntoClosure z size odd
local notation "π" => Spec.map (CommRingCat.ofHom (T.kummerClosurePull z).toRingHom)
local notation "λ₀" => Spec.algebraMap (A) (L)
local notation "pb" g:arg => arithmeticPullback g (ModuleCat.{0} (Λ))
local notation "pt" => inhabited_of_nontrivialUnit (S₀) (T.kummerUnitPolynomial z) nt
local notation "U₀" => polynomialConstructibleModel (S₀) (T.kummerUnitPolynomial z) ⟨b,T.baseFibre_complexity size z⟩ (pt)
local notation "nz" => T.kummerUnitPolynomial_nonzero z size
local notation "baseL" => ((algebraMap Ω (L)).comp (algebraMap k Ω)).toAlgebra

omit [Fintype k] in
theorem kummerCover_nonempty_of_base (nonempty : (T.domain z).Nonempty) : (T.kummerCover.domain z).Nonempty := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (eval x (T.kummerUnitPolynomial z)) (by decide : 0<2)
  let y := Fin.snoc (α := fun _ : Fin (n+1) ↦ Ω) x v
  refine ⟨y,?_⟩
  change Fin.init y ∈ T.domain z ∧ (y (Fin.last n))^2=_
  rw [show Fin.init y = x from Fin.init_snoc ..,show y (Fin.last n) = v from Fin.snoc_last ..]
  exact ⟨hx,hv.trans (T.kummerUnitPolynomial_eval z x)⟩

omit [Fintype k] in
theorem kummerUnitIntoClosure_overBase :
    (h) ≫ Spec.algebraMap Ω (B) = (π₀) ≫ Spec.algebraMap Ω (L) := by
  have c : (π) ≫ Spec.algebraMap Ω (A) = Spec.algebraMap Ω (B) := by
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact (T.kummerClosurePull z).commutes a
  rw [← c,← Category.assoc,(T.kummerUnitIntoClosure_square z size odd).w,Category.assoc]
  congr 1
  rw [← Spec.map_comp]
  rfl

/-- The explicit coefficient comparison is taken on the whole tower, so
all transition maps are retained by compact cohomology and specialization. -/
theorem kummerPermutationCompactIso_of_projection
    (projection :
      letI : Nontrivial (L) := (U₀).unitChart_nontrivial (nz)
      letI := baseL
      let D := fourierIntegralLevelDiagram (k := k) ((loc) (r))
      (tensorDiagram D).obj (permutationSheaf ((loc) (u)) ((U₀).unitChartEtale odd (nz)) (Λ)) ≅
        (D ⋙ pb (π₀)) ⋙ push (π₀) (Λ))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (q : ℕ) :
    Nonempty (T.weightedPermutationCompactModule size z w odd ι ψ q nt ≅
      T.kummerCover.ordinaryPolynomialCompactModule cover z w odd ι ψ q) := by
  let U := U₀
  let live : Nontrivial (L) := U.unitChart_nontrivial (nz)
  let := live
  let := baseL
  let D := fourierIntegralLevelDiagram (k := k) ((loc) (r))
  let top := U.unitCompactification odd
  obtain ⟨W,v,g,ov,fg,sq,sh⟩ := U.unitChart_maskedCompactShapiro (T.baseFibre_complexity size z) odd (nz)
  have : QuasiCompact v := MorphismProperty.of_isPullback (P := @QuasiCompact) sq
    (inferInstance : QuasiCompact top.j)
  let C := TauCeti.Compactification.ofHom v (g ≫ top.p) (show v ≫ g ≫ top.p = (h) ≫ Spec.algebraMap Ω (B) by
    rw [← Category.assoc,← sq.w,Category.assoc,top.obj.ι_π,T.kummerUnitIntoClosure_overBase z size odd]
    rfl)
  let upper := T.kummerCover_ordinaryCompactOnUnit z w size cover odd (T.kummerCover_nonempty_of_base z (pt)) C ι ψ q
  let phase := T.kummerUnit_maskedPhaseTower z w size cover odd (pt) live
  let cmp := Functor.isoWhiskerRight projection (U.unitChartCut ⋙ fourierCompactModuleFunctor top.j (Λ) q) ≪≫
    Functor.isoWhiskerLeft (D ⋙ pb (π₀)) (sh q).some ≪≫
    Functor.isoWhiskerRight phase.symm (fourierCompactModuleFunctor v (Λ) q)
  exact ⟨(ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso cmp) ≪≫ upper.symm⟩

end DimensionGrowth.Twists
