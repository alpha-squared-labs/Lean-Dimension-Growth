/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOnePrimeBox
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankLocal
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames

/-! The finite-field Fourier input is discharged at a prime with an
adapted frame over its residue field. The quotient equality is a polynomial
identity since the residue characteristic exceeds the cubic degree. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SingleLineRankOneQuadric
open ExceptionalFour (traceTable)

set_option maxHeartbeats 450000 in
theorem groundQuotient {k : Type} [Field k] [Fintype k] {n : ℕ} (F : Poly k n)
    (char : 3<ringChar k) (hom : F.IsHomogeneous 3) (model : presentation F) :
    presentation (geometric F) ∧ ∃ (W : Poly k 8) (P : Vec k n →ₗ[k] Vec k 8),Function.Surjective P ∧
      F=linearPullback P W ∧ presentation W := by
  obtain ⟨G,hg,L,sur,form⟩ := model
  let E := splitEndpointCoordinates k 4 4
  let P := E.symm.toLinearMap.comp L
  let H := normal G hg
  let shift (j : Fin 4) := j.natAdd 4
  let W : Poly k 8 := (∑ i : Fin 4,X (i.castAdd 4)*rename shift (H.outputs i))+rename shift G
  have cubic : W.IsHomogeneous 3 := (IsHomogeneous.sum _ _ _ fun i _ ↦
    (isHomogeneous_X k (i.castAdd 4)).mul (H.quadratic i).rename_isHomogeneous).add hg.rename_isHomogeneous
  have onto : Function.Surjective P := E.symm.surjective.comp sur
  have values (y : Vec k 8) : eval y W=dot (E y).1 (H.mapValue (E y).2)+eval (E y).2 G := by
    simp only [W,map_add,map_sum,map_mul,eval_X,eval_rename,dot];rfl
  have eq : F=linearPullback P W := by
    apply sub_eq_zero.mp
    apply MvPolynomial.eq_zero_of_eval_eq_zero
    · intro x
      rw [map_sub,eval_linearPullback,values,sub_eq_zero]
      exact (form x).trans (by rw [show E (P x)=L x from E.apply_symm_apply _];rfl)
    apply restrictTotalDegree_le_restrictDegree (Fin n) k _
    apply (mem_restrictTotalDegree _ _ _).mpr
    have deg := (hom.sub (homogeneous_linearPullback P cubic)).totalDegree_le
    have room := char.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
    exact deg.trans (by omega)
  refine ⟨?_,W,P,onto,eq,G,hg,E.toLinearMap,E.surjective,values⟩
  let ι := algebraMap k (Alg k)
  let Q := (P.toMatrix'.map ι).mulVecLin
  let e := splitEndpointCoordinates (Alg k) 4 4
  refine ⟨geometric G,hg.map _,e.toLinearMap.comp Q,e.surjective.comp (geometricQuotient_surjective P onto),?_⟩
  intro x
  have base : geometric F=linearPullback Q (geometric W) := eq ▸ linearPullback_baseChange _ P W
  rw [base,eval_linearPullback]
  have outs (i : Fin 4) : map ι (H.outputs i)=forms (Alg k) i := by fin_cases i <;> simp [H,normal,forms]
  have polynomial : geometric W=(∑ i : Fin 4,X (i.castAdd 4)*rename shift (forms (Alg k) i))+rename shift (geometric G) := by
    change map ι ((∑ i : Fin 4,X (i.castAdd 4)*rename shift (H.outputs i))+rename shift G)=_
    simp only [map_add,map_sum,map_mul,map_X,map_rename,outs];rfl
  rw [polynomial]
  simp only [map_add,map_sum,map_mul,eval_X,eval_rename]
  rfl

theorem splitOriginalRows (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) (n : ℕ) :
    OriginalRows (fun _ _ _ F ↦ presentation F) n := by
  obtain ⟨C,d,p,cp,split⟩ := nonoppositeSplitRows A fourier trace betti
  obtain ⟨d',lift⟩ := liftRows (n:=n) (b:=11) (d:=d)
  refine ⟨C,n+11,d',max p 3,cp,le_max_right ..,?_⟩
  intro k _ _ high F geo _ model
  obtain ⟨_,W,P,onto,eq,wModel⟩ := groundQuotient F ((le_max_right ..).trans_lt high) geo.1 model
  obtain ⟨l,nl,all⟩ := split k ((le_max_left ..).trans_lt high) W wModel
  let Q : Vec k 8 →ₗ[k] Vec k 1 := LinearMap.pi fun _ ↦ l
  have sur : Function.Surjective Q := fun t ↦ by
    obtain ⟨x,hx⟩ := (LinearMap.surjective_iff_ne_zero.mpr nl) (t 0)
    exact ⟨x,funext fun i ↦ by fin_cases i;exact hx⟩
  let D := (Q.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let O := D ⁻¹' {t : Vec (Alg k) 1 | t 0≠0}
  have adm := admissibleOpen_quotientPreimage Q (coordinateHyperplane_admissibleOpen k (0:Fin 1)) (geometricQuotient_surjective Q sur)
  have mask : {x : Vec k 8 | geomGrid O x}={x | l x≠0} := by
    ext x
    change D (extendVec (algebraMap k (Alg k)) x) 0≠0 ↔ l x≠0
    rw [show D (extendVec (algebraMap k (Alg k)) x)=_ from geometricQuotient_extendVec Q x]
    exact map_ne_zero _
  obtain ⟨oa,bound⟩ := lift k F W P onto eq _ O adm C cp.le (mask ▸ all)
  exact ⟨_,_,oa,bound⟩

/-- The sharp original integral box at the actual two primes, using `Claim.fourierSupport`,
trace and weights and uniform Betti on one realization. The finite lifting
hypothesis is a residue-field frame for the large prime. -/
theorem splitPrimeBox (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 8≤n) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)),
      I∈primeDyad K (B^(3/4:ℝ)) → ∀ (big : J∈primeDyad K (B^(5/4:ℝ))), I≠J →
      let : J.IsMaximal := big.2.1.isMaximal big.1
      let _ := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → singularCodim G 3 ∧ presentation G →
          CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,p,T,box⟩ := primeBox (fun _ _ _ F ↦ presentation F) K n hn (splitOriginalRows A fourier trace betti n)
  refine ⟨c,cp,max p 3,T,?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  intro _ _ F hom nz char G geo fam
  obtain ⟨cod,model⟩ := fam
  have geom := (groundQuotient G ((le_max_right ..).trans_lt char) geo.1 model).1
  exact box B high I J small big apart F hom nz ((le_max_left ..).trans_lt char) geo ⟨cod,geom,model⟩

end DimensionGrowth.SingleLineRankOneQuadric
