/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreGraphCompact
import TauCeti.RingTheory.FiniteType.PointSeparation

/-! The codimension of the support of the actual `Claim.regularTernaryCentre` rank in all three
original frequency coordinates. -/
public noncomputable section
open AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.RegularTernaryCentre
open EllipticArtinSchreier BettiPhaseGraph KummerSign
set_option synthInstance.maxHeartbeats 230000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k]
local notation "K" => Alg k
local notation "R" a:arg d:arg => Localization.Away (maskPolynomial a d)
local notation "τ" a:arg d:arg j:arg => algebraMap (Poly (Alg k) 3) (R a d) (X j)

/-- A single regular function on the original three-dimensional open
realizes every twisted Gauss rank. Its Kummer unit is the specified
power of the first coordinate, and its support estimate holds in all degrees. -/
theorem referenceGauss_signedRanks {m : ℕ} (A : Mat (Alg k) m) (b : Fin m → Poly (Alg k) 3)
    (c : Poly (Alg k) 3) (v : Vec (Alg k) m) (σ a d : Alg k) (hσ : σ ≠ 0) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    letI := Localization.Away.isDomain (maskPolynomial_ne_zero a d)
    ∃ (r : R a d) (et : Algebra.Etale (R a d) (Cover ((τ a d 0)^m)))
      (C : Vec K 3 → TauCeti.Compactification (Spec.algebraMap K (R a d))),
      (∀ w i, referenceEtale.rank (phase A b c v σ a d) ψ w i = compactTowerRank (C w).j
        (signedTower (k:=k) (r + ∑ j, algebraMap K (R a d) (w j) * (τ a d j)) ((τ a d 0)^m) et) geometricCoefficientEmbedding ψ i) ∧
      ∀ i, codimAtLeast {w | referenceEtale.rank (phase A b c v σ a d) ψ w i ≠ 0} (i-3) := by
  classical
  let Z := phase A b c v σ a d
  let t (i : Fin 3) := algebraMap (Poly (Alg k) 3) (Localization.Away (maskPolynomial a d)) (X i)
  let := Localization.Away.isDomain (maskPolynomial_ne_zero a d)
  obtain ⟨r,u,et,_,labels,support⟩ := gaussChart_signedRankCodimension a d A b c v σ hσ geometricCoefficientEmbedding ψ odd nt
  have unitEq : u = (t 0)^m := by
    by_contra hn
    obtain ⟨p,hp⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k:=Alg k) («K»:=Alg k) (sub_ne_zero.mpr hn)
    apply hp
    rw [map_sub,map_pow,sub_eq_zero]
    exact (labels p 0).2.2
  subst u
  obtain ⟨B,size⟩ := phase_bounded A b c v σ a d hσ
  let f (w : Vec (Alg k) 3) := r + ∑ j, algebraMap (Alg k) (Localization.Away (maskPolynomial a d)) (w j) * t j
  have compat (w : Vec (Alg k) 3) : graph (Z.domain w) (Z.value w) (Z.unit w) =
      chartGraphPoints (maskPolynomial a d) ![f w,(t 0)^m] := by
    have read (g : (Localization.Away (maskPolynomial a d)) →ₐ[Alg k] Alg k) : g ∘ chartGraphCoordinates (maskPolynomial a d) ![f w,(t 0)^m] =
        sectionPoint (Z.value w) (Z.unit w) (g ∘ t) := by
      funext j
      cases j using Fin.addCases with
      | left j => simp [chartGraphCoordinates,sectionPoint,t]
      | right j =>
        fin_cases j
        · exact (labels g w).2.1
        · exact (labels g w).2.2
    ext y
    constructor
    · intro hy
      have source : front y ∈ Set.range (fun g : (Localization.Away (maskPolynomial a d)) →ₐ[Alg k] Alg k ↦ g ∘ t) := by
        rw [gaussChart_points]; exact hy.1
      obtain ⟨g,eq⟩ := source
      exact ⟨g,(read g).trans ((congrArg (sectionPoint _ _) eq).trans (section_front _ _ _ hy))⟩
    · rintro ⟨g,rfl⟩
      change g ∘ chartGraphCoordinates (maskPolynomial a d) ![f w,(t 0)^m] ∈ _
      rw [read]
      exact section_mem _ _ _ _ (labels g w).1
  obtain ⟨point,_⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k:=Alg k) («K»:=Alg k) (one_ne_zero (α:=Localization.Away (maskPolynomial a d)))
  choose C ranks using fun w ↦ referenceRank_onRegularGraph (maskPolynomial a d) (f w) ((t 0)^m) Z size w
    ⟨_,(labels point w).1⟩ (compat w) et odd ψ
  refine ⟨r,et,C,ranks,?_⟩
  apply support_of_middle odd A b c v σ a d hσ ψ
  intro i lo _
  change codimAtLeast {w | referenceEtale.rank Z ψ w i ≠ 0} (i-3)
  simp_rw [ranks]
  exact support C i (by omega)

/-- The Gauss phase has the required support codimension over every odd
finite field. The constants, the frequencies, and both removed parallel
planes may all be geometric. -/
theorem referenceRank_codimension {m : ℕ} (A : Mat (Alg k) m) (b : Fin m → Poly (Alg k) 3)
    (c : Poly (Alg k) 3) (v : Vec (Alg k) m) (σ a d : Alg k) (hσ : σ ≠ 0) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    ∀ i, codimAtLeast {w | referenceEtale.rank (phase A b c v σ a d) ψ w i ≠ 0} (i-3) := by
  let := Localization.Away.isDomain (maskPolynomial_ne_zero a d)
  obtain ⟨_,_,_,_,support⟩ := referenceGauss_signedRanks A b c v σ a d hσ odd ψ nt
  exact support

end DimensionGrowth.RegularTernaryCentre
