/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseResidueFrame
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantPrimeBox
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantQuotientRows
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! The fifth-scale sieve for the finite projective base of six quaternary
quadrics. Its two primes and its finite shift set belong to the original
number-field box, with any vector vertex accounted for in the sum. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix NumberField
open scoped Classical
namespace DimensionGrowth

def finiteBaseSixCorrelationTable : List (ℝ × ℕ) :=
  finiteBaseNonoppositeTable++oppositeRankTable 10 (fun r ↦ 7-r)

theorem finiteBaseSixCorrelation_fifth : ∀ a∈finiteBaseSixCorrelationTable,6*a.1-a.2≤5*(10:ℝ)-16 := by
  intro a mem
  have bound := (List.mem_append.mp mem).elim (finiteBaseNonoppositeTable_fifth a) (finiteBaseSixOpposite_fifth a)
  linarith

theorem quotientFrequency_fifthExponent {m n : ℕ} (enough : m≤n) (table : List (ℝ × ℕ))
    (exps : ∀ a∈table,6*a.1-a.2≤5*(m:ℝ)-16) :
    ∀ a∈quotientFrequencyTable (n-m) table,(1+(1:ℝ)/5)*a.1-(1/5)*a.2≤(n:ℝ)-3-1/5 := by
  intro a h
  rcases List.mem_cons.mp h with rfl | mem
  · norm_num; linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  simp only [Nat.cast_add,Nat.cast_sub enough]
  linarith [exps e he]

/-- Join the two uniform scalar tables before restoring the original
centered correlation on nonzero displacements. -/
theorem centeredCorrelation_rows_of_scalarRows {k : Type} [Field k] [Fintype k] {n b d : ℕ}
    (F : Poly k n) (ψ : AddChar k ℂ) (nt : ψ≠1) {C D : ℝ} (cp : 0≤C) (dp : 0≤D)
    {T U : List (ℝ × ℕ)}
    (ordinary : rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0)
      (front z) (back z)) T b C)
    (opposite : rows (fun z : Vec k (n+n) ↦ if front z=0 then 0 else
      scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) U d D) :
    rows (fun z : Vec k (n+n) ↦ if front z=0 then 0 else
      correlationFT ψ (centered F Set.univ) (front z) (back z)) (T++U) (b+d) (C+D) := by
  obtain ⟨S,sets,localBounds⟩ := rows_add cp dp ordinary opposite
  refine ⟨S,sets,fun z ↦ ?_⟩
  obtain ⟨a,mem,inside,cap⟩ := localBounds z
  refine ⟨a,mem,inside,?_⟩
  dsimp only at cap ⊢
  by_cases zero : front (m:=n) (n:=n) z=0
  · rw [ite_eq_left zero,norm_zero]
    exact (norm_nonneg _).trans cap
  · rw [ite_eq_right zero,centeredCorrelation_scalarSplit ψ nt]
    rwa [ite_eq_right zero] at cap

/-- Both scalar loci on the same original twenty-parameter grid, with
one uniform table and the zero displacement reserved for the diagonal. -/
theorem finiteBaseSix_effectiveRows (gauss : Claim.quadraticAndScalarSums)
    (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀<ringChar k → ∀ (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
        (H : NormalForms k 4 6) (M : NormalForms (Alg k) 4 6),
      F.IsHomogeneous 3 → M.base.Finite → M.genericallyFinite → (∀ i,M.outputs i=geometric (H.outputs i)) →
      M.hasModel (geometric F) → (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 → rows (fun z : Vec k (10+10) ↦ if front z=0 then 0 else
        correlationFT ψ (centered F Set.univ) (front z) (back z)) finiteBaseSixCorrelationTable b C := by
  obtain ⟨C,b,p₀,cp,ordinary⟩ := finiteBaseSix_nonoppositeRows endpoint top
  obtain ⟨d,_,opposite⟩ := finiteBaseSix_oppositeFixedRows gauss
  refine ⟨C+2,b+d,p₀,by linarith,?_⟩
  intro k _ _ _ _ high F e H M hom base gen outputs model phase ψ nt odd
  exact centeredCorrelation_rows_of_scalarRows F ψ nt cp.le (by norm_num : (0:ℝ)≤2)
    (ordinary k high F e H M base gen outputs phase ψ nt) (opposite k F ψ hom ⟨M,model,base,gen⟩ nt odd)

/-- A pair of prime ideals in the 4/5 and 6/5 windows with a split
finite-base certificate at the larger prime. -/
def finiteBaseSixPrimeBox (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop :=
  ∃ c > (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B≥B₀, ∀ P Q : Ideal (𝓞 K),
    P∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : Q∈primeDyad K (B^(6/5:ℝ))), P≠Q →
    letI : Q.IsMaximal := big.2.1.isMaximal big.1
    letI := Ideal.Quotient.field Q
    ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p₀<ringChar (𝓞 K ⧸ Q) → finiteBaseSixResidueFrame (map (Ideal.Quotient.mk Q) F) →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2))

/-- One fifth-scale row budget gives the sharp original integral
estimate in every ambient dimension over an arbitrary number field. -/
theorem finiteBaseSix_goodPrimeBox (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists)
    (K : Type) [Field K] [NumberField K] (n : ℕ) : finiteBaseSixPrimeBox K n := by
  by_cases enough : 10≤n
  swap
  · refine ⟨1,by norm_num,0,0,?_⟩
    intro B _ P Q _ big _
    let : Q.IsMaximal := big.2.1.isMaximal big.1
    let _ := Ideal.Quotient.field Q
    intro F _ _ _ frame
    obtain ⟨A,_,_,onto,_⟩ := frame
    exact (enough (by simpa only [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective onto)).elim
  obtain ⟨C,b,p₀,cp,estimate⟩ := finiteBaseSix_effectiveRows gauss endpoint top
  let table := quotientFrequencyTable (n-10) finiteBaseSixCorrelationTable
  obtain ⟨d,lift⟩ := centeredCorrelation_quotientRows 10 n b
  obtain ⟨c,positive,B₀,box⟩ := scaledTable_goodPrimeBox budget difference K n d C table (1/5) (by norm_num) (by norm_num)
    (quotientFrequency_fifthExponent enough _ finiteBaseSixCorrelation_fifth)
  refine ⟨c,positive,max 3 p₀,B₀,?_⟩
  intro B high P Q small big apart
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ Q)
  intro F hom nonzero char frame
  let G := map (Ideal.Quotient.mk Q) F
  have odd : 3<ringChar (𝓞 K ⧸ Q) := (le_max_left ..).trans_lt char
  have highChar : p₀<ringChar (𝓞 K ⧸ Q) := (le_max_right ..).trans_lt char
  have nz (i : ℕ) (pos : 0 < i) (le : i ≤ 3) : (i : 𝓞 K ⧸ Q) ≠ 0 :=
    fun v ↦ (le.trans_lt odd).not_ge (Nat.le_of_dvd pos ((ringChar.spec _ _).mp v))
  let : NeZero (2:𝓞 K ⧸ Q) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:𝓞 K ⧸ Q) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  obtain ⟨rank,U,L,onto,eq,homU,H,M,base,gen,outputs,model,phase⟩ := finiteBaseSix_residueQuotient (hom.map _) frame
  have paid : 2≤(1/5:ℝ)*(effective G:ℝ) := by change 2≤(1/5:ℝ)*(effective (map (Ideal.Quotient.mk Q) F):ℝ);rw [rank]; norm_num
  apply box B high P Q (by simpa only [show (1-(1:ℝ)/5)=4/5 by norm_num] using small)
    (by simpa only [show (1+(1:ℝ)/5)=6/5 by norm_num] using big) apart F hom nonzero paid
  intro _ ψ nt
  let V (z : Vec (𝓞 K ⧸ Q) (n+n)) := if L (front z)=0 then 0 else correlationFT ψ (centered G Set.univ) (front z) (back z)
  have row : rows V table d C := by
    change rows (fun z : Vec (𝓞 K ⧸ Q) (n+n) ↦ if L (front z)=0 then 0 else
      correlationFT ψ (centered (map (Ideal.Quotient.mk Q) F) Set.univ) (front z) (back z)) _ _ _
    rw [eq]
    exact lift _ L onto U ψ nt C _ cp.le (estimate _ highChar U _ H M homU base gen outputs model phase ψ nt (by omega))
  refine ⟨V,row,?_⟩
  intro h nonvertex l
  have away : L h≠0 := by
    intro zero
    apply nonvertex
    change polar (map (Ideal.Quotient.mk Q) F) h=0
    rw [eq,polar_linearPullback,zero,show polar U 0=0 by simp [polar],map_zero]
  change _≤‖if L (front (Fin.append h l))=0 then 0 else
    correlationFT ψ (centered G Set.univ) (front (Fin.append h l)) (back (Fin.append h l))‖
  rw [show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),ite_eq_right away]

end DimensionGrowth
