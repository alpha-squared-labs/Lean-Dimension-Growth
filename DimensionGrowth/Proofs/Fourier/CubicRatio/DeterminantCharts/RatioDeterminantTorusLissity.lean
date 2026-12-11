/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioPrincipalGraphCut
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioClosedGraphOrderRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptScalarRankDescent

/-! Scalar dilation for the native the six-variable regular-pencil count determinant localization. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.RatioLeray
open BettiIncidenceBaseChange BettiPhaseGraph DimensionGrowth.Fourier KummerSign EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase
local notation "K" k:arg => Alg (k)
local notation "R" k:arg => LaurentPolynomial (Alg (k))
local notation "lift" k:arg F:arg => MvPolynomial.map (LaurentPolynomial.C : Alg (k) →+* LaurentPolynomial (Alg (k))) (F)
local notation "den" k:arg P:arg => lift k (pencilPolynomial (P)).det
local notation "native" k:arg P:arg => Localization.Away (den k P)
local notation "inc" k:arg P:arg => algebraMap (Poly (R k) 2) (native k P)
local notation "frac" k:arg P:arg ν:arg l:arg => chartFraction (den k P)
  (C (LaurentPolynomial.T 1 : R k) * lift k (pencilNumerator (P) (ν) (l)))

/-- One characteristic threshold works for every six-by-six pencil and
both frequencies. Every positive precision of every native compact row is
lisse on the entire unpulled torus. -/
theorem determinantTorus_signedRows (ι : Coeff →+* ℂ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [Algebra k (LaurentPolynomial (Alg k))],
      p₀ < ringChar k → ∀ (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2)
        [Nontrivial (native k P)] (ψ : AddChar k ℂ), ψ ≠ 1 →
        ∀ (M : TauCeti.Compactification (determinantTorusProjection P))
          (et : Algebra.Etale (native k P) (Cover ((inc k P) (den k P)))) (q : ℕ),
          signedRowLisse M ι ψ (frac k P ν l) ((inc k P) (den k P)) et q := by
  obtain ⟨p₀,rows⟩ := largePrime_constantGraph_scaledRows ι 9
  refine ⟨max 2 p₀,fun k _ _ _ large P ν l _ ψ nt M et q ↦ ?_⟩
  let D := (pencilPolynomial P).det
  let N := pencilNumerator P ν l
  let A := determinantPencilFibre (k:=k) P ν l
  let α : Alg k →+* LaurentPolynomial (Alg k) := LaurentPolynomial.C
  let peak := (0 : Fin 2).natAdd 2
  let weight := (1 : Fin 2).natAdd 2
  let H := markedChartRing (R k) weight
  have : IsDomain H := Localization.Away.isDomain (X_ne_zero weight)
  have : IsNoetherianRing (LaurentPolynomial (Alg k)) := IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial (Alg k))) _ inferInstance
  let j := algebraMap (Poly (R k) 4) H
  let h := principalMarkedGraphMap (den k P) (lift k (pencilNumerator P ν l))
  let L := algebraMap (Poly (R k) 2) (native k P)
  let v : LaurentPolynomial (Alg k) := LaurentPolynomial.T 1
  let c : (R k)ˣ := unitOfInvertible v
  let T := ((Deligne.canonicalSupportCut (Alg k) (graph (A.domain 0) (A.value 0) (A.unit 0)) 5).pull
    (componentSelectorFibreMap 4 α)).pull (markedChartOpen (R k) weight)
  have cut : T = EndpointOrthogonality.schemeSupportCut (Set.range (Spec.map (CommRingCat.ofHom h.toRingHom)).base) (4+1) :=
    principalMarkedGraph_cut D N α _ _ _ (fun _ ↦ Iff.rfl)
      (fun x hx ↦ ((determinantPencil_originalGraph (k:=k) P ν l).2.2 x hx _).mp rfl) (fun _ _ ↦ rfl) 5
  have odd : ringChar k ≠ 2 := by omega
  have tw : IsUnit (2:H) := by simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k H)
  let e := (cover_finiteEtale (j (X weight)) (IsLocalization.Away.algebraMap_isUnit (S:=H) (X weight)) tw).1
  let g := markedChartStructure (R k) weight
  have : SmoothOfRelativeDimension 4 g := markedChart_smooth _ _
  have : LocallyOfFiniteType g := inferInstance
  let J := (hasCompactification_of_compactSpace_quasiSeparatedSpace g).choose
  have bas (a : k) : h (algebraMap k H a) = algebraMap k (native k P) a := by
    change h (j (C (algebraMap k (R k) a))) = L (C (algebraMap k (R k) a))
    exact h.commutes _
  have hrs : h (j (C (c:R k)) * j (X peak)) = frac k P ν l := by
    rw [map_mul,principalMarkedGraphMap_apply,principalMarkedGraphMap_apply,principalGraphEval_value]
    rw [show principalGraphEval (den k P) (lift k (pencilNumerator P ν l)) (C (c:R k)) = L (C v) from
      (principalGraphEval _ _).commutes v]
    simp only [chartFraction, map_mul, mul_assoc, L, v]
  have hus : h (j (X weight)) = L (den k P) :=
    (principalMarkedGraphMap_apply _ _ _).trans (principalGraphEval_unit ..)
  have fac : Spec.map (CommRingCat.ofHom h.toRingHom) ≫ g = determinantTorusProjection P := by
    change _ ≫ Spec.algebraMap _ _ ≫ Spec.algebraMap _ _ = Spec.algebraMap _ _ ≫ Spec.algebraMap _ _
    simp only [Spec.algebraMap,←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h.commutes))
  apply signedRowLisse_of_closedGraph h.toRingHom bas _ _ _ _ hrs hus e et T ι ψ odd 4 cut g J _ fac M q
  have : IsScalarTower (Alg k) (Polynomial (Alg k)) (R k) := IsScalarTower.of_algebraMap_eq
    (fun x ↦ (Polynomial.toLaurent_C x).symm)
  have : Algebra.Smooth (Alg k) (Polynomial (Alg k)) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth (Polynomial (Alg k)) (R k) := Algebra.Smooth.of_isLocalization_Away Polynomial.X
  have : Algebra.Smooth (Alg k) (R k) := Algebra.Smooth.comp (Alg k) (Polynomial (Alg k)) (R k)
  intro n
  exact rows k (by omega) 2 A (determinantPencil_bounded_nine P ν l) ψ nt (R k) c (fun _ ↦ rfl)
    J e (q:ℤ) (Opposite.op n)

end DimensionGrowth.RatioLeray
