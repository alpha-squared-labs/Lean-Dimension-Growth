/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagVertexShiftPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.NormalFlagQuadricComponent
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricLocalRowsOriginal

/-! The nonopposite row of the quadric-span count in effective rank at least ten at the
exceptional-shift prime, on the specified original hyperplane, including cubics with a vertex. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The exceptional shift set in the geometric row is the reduction
of the saturated original section vertex. Both endpoint tests are
evaluated on the same open in the original residue coordinates. -/
@[expose] def positiveFlagLocalRowsAt {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (J : Ideal (𝓞 K)) (C : ℝ) (b : ℕ) : Prop :=
  let E := sectionVertexSpace (map (algebraMap (𝓞 K) K) F) H
  ∀ (k : Type) [Field k] [Fintype k] (φ : 𝓞 K →+* k), RingHom.ker φ = J →
    ∀ ψ : AddChar k ℂ, ψ ≠ 1 →
    let r := (algebraMap k (Alg k)).comp φ
    ∃ O : Set (Vec (Alg k) n), admissibleOpen (integralPlaneReduction H r) O b ∧
      fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (integralPlaneReduction E r : Set _) (front z) then 0 else
        scalarPiece ψ (map φ F) {x | geomGrid O x} (fun _ _ a t ↦ a*t*(a+t) ≠ 0) (front z) (back z)) C b

theorem positiveFlagLocalRows_of_rank (rows : Claim.quadricLocalRows) (n s : ℕ) (hs : 10 ≤ s) :
    ∃ (C : ℝ) (b p₀ : ℕ), ∀ (K : Type) [Field K] [NumberField K] (F : Poly (𝓞 K) n)
      (H : Submodule K (Vec K n)) (J : Ideal (𝓞 K)), effective (map (algebraMap (𝓞 K) K) F) = s →
      positiveFlagReductionAt F H p₀ J → positiveFlagGeometryAt F H J → sectionVertexReductionAt F H J →
      positiveFlagLocalRowsAt F H J C b := by
  obtain ⟨C,b,p,_,localRows⟩ := quadricLocalRows_original rows n s hs
  refine ⟨C,b,max p 3,?_⟩
  intro K _ _ F H J full retain geometry vertices
  unfold positiveFlagLocalRowsAt
  dsimp only
  intro k _ _ φ residue ψ nontriv
  let g := map φ F
  let Hₖ := integralPlaneReduction H φ
  obtain ⟨char,geo,positive,ground,_⟩ := retain k φ residue
  obtain ⟨rank,cod,components⟩ := geometry k φ residue
  obtain ⟨_,vertexGeom,_,_⟩ := vertices k φ residue
  have larger : 3 < ringChar (Alg k) := ((le_max_right ..).trans_lt char).trans_eq (Algebra.ringChar_eq k (Alg k))
  have nz (i : ℕ) (pos : 0 < i) (low : i ≤ 3) : (i : Alg k) ≠ 0 := fun zero ↦
    (low.trans_lt larger).not_ge (Nat.le_of_dvd pos ((ringChar.spec (Alg k) i).mp zero))
  let : NeZero (2:Alg k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  have span : quadricSpan g := quadricSpan_of_positiveBinaryFlag geo.1 cod positive
  have flag : positiveBinaryFlag (geometric g) (baseSpace Hₖ) := ground.symm ▸ positive
  obtain ⟨O,adm,bound⟩ := localRows k g ((le_max_left ..).trans_lt char) geo (rank.trans full)
    cod span Hₖ flag components
  refine ⟨O,ground ▸ adm,?_⟩
  rw [vertexGeom,←ground]
  exact bound ψ nontriv

/-- At full rank the same local estimate uses the original cubic itself. -/
theorem positiveFlagLocalRows_of_reduction (rows : Claim.quadricLocalRows) (n : ℕ) (hn : 10 ≤ n) :
    ∃ (C : ℝ) (b p₀ : ℕ), ∀ (K : Type) [Field K] [NumberField K] (F : Poly (𝓞 K) n)
      (H : Submodule K (Vec K n)) (J : Ideal (𝓞 K)), effective (map (algebraMap (𝓞 K) K) F) = n →
      positiveFlagReductionAt F H p₀ J → positiveFlagGeometryAt F H J → sectionVertexReductionAt F H J →
      positiveFlagLocalRowsAt F H J C b :=
  positiveFlagLocalRows_of_rank rows n n hn

/-- Simultaneously impose an independent characteristic threshold and a
bounded nonvanishing certificate. The nonopposite table is evaluated on
the original n-coordinate displacement and frequency grids for every s ≥ 10. -/
theorem positiveFlagLocalRows_sameShiftPrime_avoiding (select : Claim.onePrimeForShifts)
    (rows : Claim.quadricLocalRows) (K : Type) [Field K] [NumberField K] (n s : ℕ)
    (hn : 10 ≤ n) (hs : 10 ≤ s) (A W : ℝ) (one : 1 ≤ A) (outer : 1 ≤ W) (p₀ : ℕ) (d : ℝ) :
    ∃ (C B₀ Cₗ : ℝ) (b : ℕ), 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := map (algebraMap (𝓞 K) K) F
      let E := sectionVertexSpace f H
      geoForm 3 f → effective f=s → singularCodim f 3 → largeCoefficients f (A*B^(19/25:ℝ)) →
      finrank K H+1=n → planeHeight H ≤ A*B^A → planeHeight E ≤ A*B^A →
      positiveBinaryFlag (geometric f) (baseSpace H) → ∀ I ∈ primeDyad K (B^(4/5:ℝ)),
      ∀ t : 𝓞 K, t ≠ 0 → ((Ideal.span {t}).absNorm:ℝ) ≤ B^d →
        ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J ≠ I ∧ t ∉ J ∧ shiftBoxCongruences F J W B C ∧ shiftPrimeEstimates F E B A C I J ∧
          positiveFlagReductionAt F H p₀ J ∧ positiveFlagGeometryAt F H J ∧ sectionVertexReductionAt F H J ∧
          positiveFlagLocalRowsAt F H J Cₗ b := by
  obtain ⟨Cₗ,b,p,localRows⟩ := positiveFlagLocalRows_of_rank rows n s hs
  obtain ⟨C,B₁,oc,primes⟩ := positiveFlagVertex_of_shiftPrime select K n (by omega) A W one outer (max p p₀) d
  refine ⟨C,B₁,Cₗ,b,oc,?_⟩
  intro F H B big f E geo full cod coeff hyper hH hE flag I inI t nz ht
  obtain ⟨J,inJ,neq,avoid,raw,est,retain,geometry,vertex⟩ :=
    primes F H B big geo ((show 8 ≤ s by omega).trans_eq full.symm) cod coeff hyper hH hE flag I inI t nz ht
  have keep {q : ℕ} (le : q ≤ max p p₀) : positiveFlagReductionAt F H q J := by
    intro k _ φ res
    obtain ⟨larger,data⟩ := retain k φ res
    exact ⟨le.trans_lt larger,data⟩
  exact ⟨J,inJ,neq,avoid,raw,est,keep (le_max_right ..),geometry,vertex,
    localRows K F H J full (keep (le_max_left ..)) geometry vertex⟩

/-- At full effective rank a single prime supplies the arithmetic
exceptional-shift estimates and the local nonopposite estimate. The
two inputs are the certificate-preserving `Claim.onePrimeForShifts` and the finite-field row. -/
theorem positiveFlagLocalRows_sameShiftPrime (select : Claim.onePrimeForShifts) (rows : Claim.quadricLocalRows)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A : ℝ) (one : 1 ≤ A) :
    ∃ (C B₀ Cₗ : ℝ) (b : ℕ), 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := map (algebraMap (𝓞 K) K) F
      let E := sectionVertexSpace f H
      geoForm 3 f → effective f=n → singularCodim f 3 → largeCoefficients f (A*B^(19/25:ℝ)) →
      finrank K H+1=n → planeHeight H ≤ A*B^A → planeHeight E ≤ A*B^A →
      positiveBinaryFlag (geometric f) (baseSpace H) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J ≠ I ∧
        shiftPrimeEstimates F E B A C I J ∧ sectionVertexReductionAt F H J ∧ positiveFlagLocalRowsAt F H J Cₗ b := by
  obtain ⟨C,B₁,Cₗ,b,oc,primes⟩ := positiveFlagLocalRows_sameShiftPrime_avoiding select rows K n n hn hn A 1 one le_rfl 0 0
  refine ⟨C,B₁,Cₗ,b,oc,?_⟩
  intro F H B big f E geo full cod coeff hyper hH hE flag I inI
  have unit : ((Ideal.span {(1:𝓞 K)}).absNorm:ℝ) ≤ B^(0:ℝ) := by simp
  obtain ⟨J,inJ,neq,_,_,est,_,_,vertex,localRows⟩ :=
    primes F H B big geo full cod coeff hyper hH hE flag I inI 1 one_ne_zero unit
  exact ⟨J,inJ,neq,est,vertex,localRows⟩

end DimensionGrowth
