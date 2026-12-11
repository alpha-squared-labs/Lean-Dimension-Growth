/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticFlag
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedCoordinateBaseChange

/-! The signed rank sum on the punctured arithmetic line. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "B" => parameterSite
local instance signedCurveArithmeticRightAdjoint (n : ℕ) (S T : (B).Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange (B) g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
      (SmallEtale.topology (B) S.obj S.property) (SmallEtale.topology (B) T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat_siteUniverse _ _ _
local instance signedCurveArithmeticWeakSheafify (n : ℕ) (T : (B).Scheme) (V : SmallEtale (B) T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology (B) T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat_siteUniverse _ _ _ _
variable {k L : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (v : Fin 1)
local notation "A" => signedCoordinateRing L v
local notation "π" => Spec.algebraMap L (A)
local notation "Ω" => AlgebraicClosure L
local notation "χ" => (coefficientCharacter ι ψ).compAddMonoidHom (Algebra.trace k L).toAddMonoidHom
local notation "loc" => algebraMap (Poly L 1) (A)
local notation "u" => (loc) (X v)
local notation "unit" => IsLocalization.Away.algebraMap_isUnit (S:=A) (X v)
local notation "U" => (B).obj (Spec (.of (A))) (signedCoordinate_small v (B))
variable (x : GeometricPoint (Spec (.of (signedCoordinateRing L v))))
    (jc : CompactificationOf (Over.mk (Spec.algebraMap L (signedCoordinateRing L v))))
    (odd : ringChar L ≠ 2) (f : Poly L 1)
local notation "r" => signedCoordinateCompactRank v (B) ι ψ x jc odd f
local notation "two" => signedCoordinate_two v odd

theorem signedCoordinateCompactRank_curveSupport (i : ℤ) (one : i ≠ 1) (hi : i ≠ 2) : (r) i = 0 := by
  by_cases h0 : i = 0
  · subst i
    exact signedCoordinateCompactRank_zero ι ψ (B) v x jc odd (by decide) f
  let : SmoothOfRelativeDimension 1 (π) := signedCoordinate_smooth L v
  have : IsNoetherian (U).obj := inferInstanceAs (IsNoetherian (Spec (.of (A))))
  let τ := signedPhaseRepresentation 2 ((loc) f) (u) (unit) (two) (χ) x
  let F := LAdicSheaf.representationSheaf (B) (U) x τ
    (signedPhaseRepresentation_continuous 2 ((loc) f) (u) (unit) (two) (χ) x)
  have : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (B) (U) 2 (π) jc (Ω) F i) := by
    by_cases neg : i < 0
    · exact ModuleCat.subsingleton_of_isZero
        (LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_neg (B) (U) 2 (π) jc (Ω) F i neg)
    · exact LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_of_two_lt
        (B) (U) 2 (π) jc (Ω) F i (by omega)
  have eq := signedPhase_finrank 2 ((loc) f) (u) (unit) (two) (χ) x (B) (signedCoordinate_small v (B)) jc i
  rw [Module.finrank_zero_of_subsingleton] at eq
  exact (Nat.mul_eq_zero.mp eq.symm).resolve_left Module.finrank_pos.ne'

theorem signedCoordinateCompactRank_curveSum (nt : ψ ≠ 1) (D : ℕ)
    (large : D*2 < ringChar L) (deg : f.totalDegree ≤ D) (ds : Finset ℤ) :
    ∑ i ∈ ds, (r) i ≤ 2*(D*2+1)+2 := by
  let : Fact (ringChar L).Prime := ⟨CharP.char_is_prime L _⟩
  obtain ⟨a,_,card⟩ := FiniteField.card L (ringChar L)
  have e := signedCoordinateCompactRank_euler v (B) ι ψ x jc _ a card odd.symm odd nt (by decide) f D large deg
  have z := signedCoordinateCompactRank_zero ι ψ (B) v x jc odd (by decide) f
  have top := signedCoordinateCompactRank_curveTop ι ψ (B) odd v x jc f
  have e2 : sectionEuler (fun i : ℕ ↦ (r) i) 2 = ((r) 2 : ℤ) - (r) 1 := by
    simp [sectionEuler,Finset.sum_range_succ,z]
    abel
  rw [show 2*1=2 by decide,e2,pow_one] at e
  rw [← Nat.cast_le (α:=ℤ),Int.natCast_natAbs,abs_le] at e
  let support : Finset ℤ := {1,2}
  have sub : ∑ i ∈ ds ∩ support, (r) i = ∑ i ∈ ds, (r) i := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i mem h
    have : i ∉ support := fun h' ↦ h (Finset.mem_inter.mpr ⟨mem,h'⟩)
    simp [support] at this
    exact signedCoordinateCompactRank_curveSupport ι ψ v x jc odd f i this.1 this.2
  have bound : ∑ i ∈ ds ∩ support, (r) i ≤ ∑ i ∈ support, (r) i :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  rw [sub] at bound
  simp [support] at bound
  omega

end DimensionGrowth.BettiPhaseGraph
