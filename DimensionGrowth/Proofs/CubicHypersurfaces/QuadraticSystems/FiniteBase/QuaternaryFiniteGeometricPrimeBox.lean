/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteStableProjective
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantPrimeBox
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient

/-! Both scalar loci in the original residue coordinates. The full
five-row table pays for the two-prime count with either effective
dimension at least ten or a physical shift pool with only its zero vertex. -/
public noncomputable section
open Matrix MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier

theorem quaternaryFinite_geometricCorrelationRows (gauss : Claim.quadraticAndScalarSums)
    (base : EtaleData) (ι : Coeff →+* ℂ) (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (f : ℕ) (top : quaternaryFiniteTopRankSupport (base.withGeometricRanks ι) f) (lo : 4≤f) (hi : f≤10) :
    let n := f+4
    let table := quaternaryFiniteBaseTable f++oppositeRankTable n (fun r ↦ 7-r)
    ∃ (C : ℝ) (d p : ℕ),0<C ∧ (∀ a∈table,6*a.1-a.2≤5*(n:ℝ)-16) ∧
      ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k → ∀ F : Poly k n,
        geoForm 3 F → geomNormal F 4 f (fun M ↦ M.base.Finite ∧ M.genericallyFinite) →
        ∀ ψ : AddChar k ℂ,ψ≠1 → ringChar k≠2 →
          rows (fun z : Vec k (n+n) ↦ if front z=0 then 0 else correlationFT ψ (centered F Set.univ) (front z) (back z))
            table d C := by
  intro n table
  obtain ⟨C,b,p,cp,ordinary⟩ := quaternaryFinite_geometricNonoppositeRows base ι orth f lo top
  obtain ⟨d,opposite⟩ := quaternaryFinite_oppositeFixedRows gauss f lo
  refine ⟨C+2,b+d,p,by linarith,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact (quaternaryFiniteBaseTable_fifth f lo hi a ha).trans_eq (by dsimp [n];push_cast;ring)
    exact quaternaryFinite_oppositeTable_fifth n (by dsimp [n];omega) a ha
  · rintro k _ _ _ _ high F geo ⟨M,model,finite,gen⟩ ψ nt odd
    obtain ⟨L,onto,val⟩ := model
    let K := Alg k
    have dims : finrank K (Vec K (f+4))=finrank K (Vec K f × Vec K 4) := by simp [finrank_prod]
    let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
    let E : Endpoint k (f+4) f 4 :=
      ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,val⟩
    have model : M.hasModel (geometric F) := ⟨L,onto,val⟩
    have use := ordinary k high E M.independent rfl finite gen ψ nt
    have identity (h l : Vec k n) : E.original ψ h l true=scalarPiece ψ F Set.univ
        (fun _ _ a r ↦ a*r*(a+r)≠0) h l := original_pair_scalarPiece E ψ h l
    simp only [identity] at use
    exact centeredCorrelation_rows_of_scalarRows F ψ nt cp.le (by norm_num : (0:ℝ)≤2)
      use
      (opposite k F ψ geo.1 ⟨M,model,finite,gen⟩ nt odd)

theorem quaternaryFinite_geometricPrimeBox (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (K : Type) [Field K] [NumberField K] (f n : ℕ)
    (top : quaternaryFiniteTopRankSupport (base.withGeometricRanks ι) f) (lo : 4≤f) (hi : f≤10) (fit : f+4≤n) :
    ∃ (p : ℕ) (c : ℝ),0<c ∧ ∃ R≥(1:ℝ), ∃ T : ℝ,∀ B≥T, ∀ I J : Ideal (𝓞 K),
      I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))),I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 → p<ringChar (𝓞 K ⧸ J) →
        let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → geomNormal G 4 f (fun M ↦ M.base.Finite ∧ M.genericallyFinite) →
        (6≤f ∨ (10≤n ∧ ∀ h∈shiftPool (K:=K) n I (R*B),(Ideal.Quotient.mk J) ∘ h∈vertex G → h=0)) →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  let s := f+4
  let T := quaternaryFiniteBaseTable f++oppositeRankTable s (fun r ↦ 7-r)
  obtain ⟨C,d,p,cp,cost,estimate⟩ := quaternaryFinite_geometricCorrelationRows gauss base ι orth f top lo hi
  let U := quotientFrequencyTable (n-s) T
  obtain ⟨b,lift⟩ := centeredCorrelation_quotientRows s n d
  obtain ⟨c,pos,R,ro,B₀,box⟩ := scaledMaskedTable_goodPrimeBox_of_vertex budget difference K n n b (by omega) C U (1/5) (by norm_num) (by norm_num)
    (quotientFrequency_fifthExponent fit T cost)
  refine ⟨max 3 p,c,pos,R,ro,B₀,?_⟩
  intro B large I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let k := 𝓞 K ⧸ J
  let _ := Fintype.ofFinite k
  intro F hom nz high G geo geom vertices
  have char : 3<ringChar k := (le_max_left ..).trans_lt high
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun h ↦ by
    have := Nat.le_of_dvd (by decide : 0<3) ((ringChar.spec k 3).mp (by simpa using h))
    omega⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  obtain ⟨rank,W,L,onto,eq,geoW,modelW⟩ :=
    normalForms_residueQuotient _ (fun M _ h pres deg ↦ M.genericallyFinite_effective pres h.2 deg) char geo geom
  obtain ⟨s',paid,allowed⟩ : ∃ s' : ℕ,2≤(1/5:ℝ)*(s':ℝ) ∧
      (s'=effective G ∨ (s'=n ∧ ∀ h∈shiftPool (K:=K) n I (R*B),(Ideal.Quotient.mk J) ∘ h∈vertex G → h=0)) := by
    rcases vertices with six|⟨ten,alone⟩
    · refine ⟨effective G,?_,Or.inl rfl⟩
      rw [rank,Nat.cast_add,Nat.cast_ofNat]
      linarith [show (6:ℝ)≤f by exact_mod_cast six]
    exact ⟨n,by linarith [show (10:ℝ)≤n by exact_mod_cast ten],Or.inr ⟨rfl,alone⟩⟩
  have empty : complexity (∅ : Set (Vec (Alg k) n)) n := ⟨le_rfl,[],by simp,by simp,by ext; simp⟩
  apply box B large I J (by simpa only [show (1-(1:ℝ)/5)=4/5 by norm_num] using small)
    (by simpa only [show (1+(1:ℝ)/5)=6/5 by norm_num] using big) apart F hom nz s' paid allowed ∅ empty (Or.inl rfl)
  intro _ ψ nt
  let V (z : Vec k (n+n)) := if L (front z)=0 then 0 else correlationFT ψ (centered G Set.univ) (front z) (back z)
  have row : rows V U b C := by
    change rows (fun z : Vec k (n+n) ↦ if L (front z)=0 then 0 else correlationFT ψ (centered G Set.univ) (front z) (back z)) U b C
    rw [eq]
    exact lift k L onto W ψ nt C T cp.le (estimate k ((le_max_right ..).trans_lt high) W geoW modelW ψ nt (by omega))
  refine ⟨V,row,?_⟩
  intro h outside l
  have away : L h≠0 := by
    intro zero
    apply outside
    change polar G h=0
    rw [eq,polar_linearPullback,zero,show polar W 0=0 by simp [polar],map_zero]
  have mask : {y : Vec k n | ¬geomGrid (∅ : Set _) y}=Set.univ := by ext; simp [geomGrid]
  rw [mask,←centeredCorrelation_scalarSplit ψ nt]
  change _≤‖if L (front (Fin.append h l))=0 then 0 else
    correlationFT ψ (centered G Set.univ) (front (Fin.append h l)) (back (Fin.append h l))‖
  rw [show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),ite_eq_right away]

end DimensionGrowth
